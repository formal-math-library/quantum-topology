import Canon.Lemmas.Skein.SLnCut.FoldFrames
import Canon.Lemmas.Skein.SLnCut.VertexPatch

/-!
# The framed points of a web changed at a vertex

A web changed in a vertex window has, outside the times near the vertex, the framed points of the
web and there those of the patch.  For a patch given in coordinates by curves of the time measured
from the vertex these are rays along the curves.

## Main definitions

* `Skein.SLnCut.outerEndFrames`: the framed points outside the times near the vertex.
* `Skein.SLnCut.coordRays`: the rays at a point given in coordinates.

## Main results

* `Skein.SLnCut.IsVertexPatch.webFrames_spliceEnds`,
  `Skein.SLnCut.IsVertexPatch.webVertices_spliceEnds`: the changed web.
* `Skein.SLnCut.framedPoints_coordFrame_depth`: the rays of a patch given in coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel WallTangle WebPicture

section Splice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {p : S × ℝ} {b : Bool} {ρ R : ℝ} {N : Set (S × ℝ)}
  {G : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The oriented framed points of the web at the times not within `ρ` of the ends `b` at `p`. -/
def outerEndFrames (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (p : S × ℝ) (b : Bool) (ρ : ℝ) :
    Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
  (⋃ i, framedPoints (c i) univ) ∪
    {x | ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, ¬((endFrame e (j, b)).proj = p ∧ depth b t < ρ) ∧
      ∃ α β δ : ℝ, 0 < α ∧ 0 < β ∧ x = ⟨(e j t).proj, α • curveVelocity (e j) (Icc 0 1) t,
        β • (e j t).2 + δ • curveVelocity (e j) (Icc 0 1) t⟩}

omit [IsManifold I ∞ S] in
/-- The framed points outside the times near the vertex are framed points of the web. -/
theorem outerEndFrames_subset : outerEndFrames c e p b ρ ⊆ webFrames c e := by
  rintro x (hx | ⟨j, t, ht, -, hx⟩)
  exacts [.inl hx, .inr (mem_iUnion.2 ⟨j, t, ht, hx⟩)]

omit [IsManifold I ∞ S] in
/-- The framed points outside the times near the vertex are off the window. -/
theorem fst_notMem_of_mem_outerEndFrames (hW : IsVertexWindow c e p b ρ N)
    {x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ outerEndFrames c e p b ρ) : x.1 ∉ N := by
  rcases hx with hx | ⟨j, t, ht, hne, α, β, δ, -, -, rfl⟩
  · obtain ⟨i, t, -, α, β, δ, -, -, rfl⟩ := mem_iUnion.1 hx
    exact hW.circle i t
  · exact fun hN => hne (hW.only j t ht hN)

/-- **The framed points of a changed web.** -/
theorem IsVertexPatch.webFrames_spliceEnds (hG : IsVertexPatch e p b ρ R N G) :
    webFrames c (spliceEnds e p b R G) = outerEndFrames c e p b ρ ∪
      ⋃ j ∈ {j | (endFrame e (j, b)).proj = p}, framedPoints (G j) (endTimes b ρ) := by
  set e' := spliceEnds e p b R G
  have hin : ∀ j, (endFrame e (j, b)).proj = p → ∀ t ∈ endTimes b ρ, ∀ α β δ : ℝ,
      (⟨(e' j t).proj, α • curveVelocity (e' j) (Icc 0 1) t,
        β • (e' j t).2 + δ • curveVelocity (e' j) (Icc 0 1) t⟩ :
          TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) =
        ⟨(G j t).proj, α • curveVelocity (G j) (endTimes b ρ) t,
          β • (G j t).2 + δ • curveVelocity (G j) (endTimes b ρ) t⟩ := by
    intro j hj t ht α β δ
    have h := hG.spliceEnds_of_mem hj ht
    have hv := hG.curveVelocity_spliceEnds_of_mem hj ht
    refine tangentPair_ext (congrArg TotalSpace.proj h) (congrArg (α • · : E × ℝ → E × ℝ) hv) ?_
    exact congrArg₂ (fun x y : E × ℝ => β • x + δ • y)
      (congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) h) hv
  have hout : ∀ j t, ¬((endFrame e (j, b)).proj = p ∧ depth b t < ρ) → ∀ α β δ : ℝ,
      (⟨(e' j t).proj, α • curveVelocity (e' j) (Icc 0 1) t,
        β • (e' j t).2 + δ • curveVelocity (e' j) (Icc 0 1) t⟩ :
          TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) =
        ⟨(e j t).proj, α • curveVelocity (e j) (Icc 0 1) t,
          β • (e j t).2 + δ • curveVelocity (e j) (Icc 0 1) t⟩ := by
    intro j t hne α β δ
    have h : e' j =ᶠ[𝓝 t] e j :=
      hG.eventually_spliceEnds_eq fun hj => not_lt.1 fun h => hne ⟨hj, h⟩
    have hv := curveVelocity_congr_nhds (s := Icc (0 : ℝ) 1) h
    refine tangentPair_ext (congrArg TotalSpace.proj h.self_of_nhds)
      (congrArg (α • · : E × ℝ → E × ℝ) hv) ?_
    exact congrArg₂ (fun x y : E × ℝ => β • x + δ • y)
      (congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
        h.self_of_nhds) hv
  ext x
  simp only [webFrames, outerEndFrames, mem_union, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro (hx | ⟨j, t, ht, α, β, δ, hα, hβ, rfl⟩)
    · exact .inl (.inl hx)
    by_cases hc : (endFrame e (j, b)).proj = p ∧ depth b t < ρ
    · exact .inr ⟨j, hc.1, t, ⟨ht, hc.2⟩, α, β, δ, hα, hβ, hin j hc.1 t ⟨ht, hc.2⟩ α β δ⟩
    · exact .inl (.inr ⟨j, t, ht, hc, α, β, δ, hα, hβ, hout j t hc α β δ⟩)
  · rintro ((hx | ⟨j, t, ht, hc, α, β, δ, hα, hβ, rfl⟩) | ⟨j, hj, t, ht, α, β, δ, hα, hβ, rfl⟩)
    · exact .inl hx
    · exact .inr ⟨j, t, ht, α, β, δ, hα, hβ, (hout j t hc α β δ).symm⟩
    · exact .inr ⟨j, t, ht.1, α, β, δ, hα, hβ, (hin j hj t ht α β δ).symm⟩

/-- **The vertices of a changed web**: the one at the point has moved. -/
theorem IsVertexPatch.webVertices_spliceEnds (hG : IsVertexPatch e p b ρ R N G)
    (hW : IsVertexWindow c e p b ρ N) {j₀ : Fin nE} (hj₀ : (endFrame e (j₀, b)).proj = p) :
    webVertices (spliceEnds e p b R G) =
      (webVertices e \ {p}) ∪ {(G j₀ (endTime b)).proj} := by
  have hp₀ := (hG.endFrame_of_eq hW hj₀)
  ext z
  constructor
  · rintro ⟨hz, y, rfl⟩
    by_cases hy : (endFrame e y).proj = p
    · obtain ⟨j, b'⟩ := y
      obtain rfl : b' = b := hW.dir (j, b') hy
      refine .inr ?_
      rw [mem_singleton_iff, (hG.endFrame_of_eq hW hy).1]
      exact congrArg TotalSpace.proj (hG.frame j j₀ hy hj₀)
    · rw [(hG.endFrame_of_ne hW hy).1] at hz ⊢
      exact .inl ⟨⟨hz, y, rfl⟩, hy⟩
  · rintro (⟨⟨hz, y, rfl⟩, hy⟩ | rfl)
    · exact ⟨hz, y, by rw [(hG.endFrame_of_ne hW hy).1]⟩
    · exact ⟨hW.interior _ hp₀.2.2, (j₀, b), by rw [hp₀.1]⟩

/-- The states of a changed web: they are at the boundary, where nothing changes. -/
theorem IsVertexPatch.webStates_spliceEnds (hG : IsVertexPatch e p b ρ R N G)
    (hW : IsVertexWindow c e p b ρ N) (s : Fin nE → Bool → Fin n) :
    webStates (spliceEnds e p b R G) s = webStates e s := by
  funext k
  ext z
  constructor <;> rintro ⟨hz, y, rfl, hs⟩ <;> by_cases hy : (endFrame e y).proj = p
  · rw [(hG.endFrame_of_eq hW hy).1] at hz
    exact absurd hz (Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S))
      (hW.interior _ (hG.endFrame_of_eq hW hy).2.2))
  · rw [(hG.endFrame_of_ne hW hy).1] at hz ⊢
    exact ⟨hz, y, rfl, hs⟩
  · exact absurd (hy ▸ hz) (Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S))
      (hW.interior _ hW.mem))
  · exact ⟨hz, y, by rw [(hG.endFrame_of_ne hW hy).1], hs⟩

end Splice

section Rays

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The rays at the point with the coordinates `q` along `v` with the framing `f`. -/
def coordRays (ψ : Coords → S × ℝ) (q v f : Coords) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
  {x | ∃ α β δ : ℝ, 0 < α ∧ 0 < β ∧ x = ⟨ψ q, α • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q v,
    β • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q f + δ • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q v⟩}

variable {ψ : Coords → S × ℝ}

/-- The rays at a point given in coordinates are based at that point. -/
theorem fst_of_mem_coordRays {q v f : Coords} {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hx : x ∈ coordRays ψ q v f) : x.1 = ψ q := by
  obtain ⟨α, β, δ, -, -, rfl⟩ := hx
  rfl

/-- A positive multiple of the velocity gives the same rays. -/
theorem coordRays_smul (q v f : Coords) {l : ℝ} (hl : 0 < l) :
    coordRays ψ q (l • v) f = coordRays ψ q v f := by
  have hlin : fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q (l • v) =
      l • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q v :=
    map_smul (mfderiv 𝓘(ℝ, Coords) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q) l v
  ext x
  simp only [coordRays, mem_ofPred_eq, hlin]
  constructor
  · rintro ⟨a, b, c, ha, hb, rfl⟩
    exact ⟨a * l, b, c * l, mul_pos ha hl, hb, by rw [smul_smul, smul_smul]⟩
  · rintro ⟨a, b, c, ha, hb, rfl⟩
    exact ⟨a / l, b, c / l, div_pos ha hl, hb,
      by rw [smul_smul, smul_smul, div_mul_cancel₀ a hl.ne', div_mul_cancel₀ c hl.ne']⟩

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}

/-- With upward framing the rays are those of upward framing. -/
theorem coordRays_up (hψ : IsWallChart o A ch ψ) (q v : Coords) :
    coordRays ψ q v (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = upRays ψ q v := by
  have h2 : fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      ((0, 1) : ModelVec) := by
    rw [← one_smul ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))]
    exact (fibreVec_single_two hψ q 1).trans rfl
  ext y
  simp only [coordRays, upRays, mem_ofPred_eq, h2]

/-- Every small distance from the end is reached at a time near that end. -/
theorem exists_mem_endTimes (b : Bool) {ρ u : ℝ} (hρ : ρ ≤ 1) (hu : u ∈ Ico 0 ρ) :
    ∃ t ∈ endTimes b ρ, depth b t = u := by
  have hd := depth_depth b u
  exact ⟨depth b u, ⟨depth_mem (b := b) ⟨hu.1, by linarith [hu.2]⟩,
    show depth b (depth b u) < ρ by rw [hd]; exact hu.2⟩, hd⟩

/-- **The rays of curves given in coordinates** at the time measured from an end. -/
theorem framedPoints_coordFrame_depth (hψ : IsWallChart o A ch ψ) {b : Bool} {ρ : ℝ} (hρ : ρ ≤ 1)
    {Γ Φ : ℝ → Coords} (hΓ : DifferentiableOn ℝ Γ (Ico 0 ρ)) :
    framedPoints (fun t => coordFrame (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (Γ (depth b t)) (Φ (depth b t)))
        (endTimes b ρ) =
      ⋃ u ∈ Ico 0 ρ,
        coordRays ψ (Γ u) ((bif b then (-1 : ℝ) else 1) • derivWithin Γ (Ico 0 ρ) u) (Φ u) := by
  have hdd : ∀ t, HasDerivAt (depth b) (bif b then (-1 : ℝ) else 1) t := fun t => by
    cases b
    · exact (show depth false = fun x : ℝ => x from rfl) ▸ hasDerivAt_id' t
    · exact (show depth true = fun x : ℝ => 1 - x from rfl) ▸ (hasDerivAt_id' t).const_sub 1
  have hv : ∀ t ∈ endTimes b ρ, derivWithin (fun t => Γ (depth b t)) (endTimes b ρ) t =
      (bif b then (-1 : ℝ) else 1) • derivWithin Γ (Ico 0 ρ) (depth b t) := fun t ht =>
    ((hΓ _ (depth_mem_Ico ht)).hasDerivWithinAt.scomp t (hdd t).hasDerivWithinAt
      fun r hr => depth_mem_Ico hr).derivWithin (uniqueDiffOn_endTimes hρ t ht)
  have hvel : ∀ t ∈ endTimes b ρ, @Eq ModelVec
      (curveVelocity (fun t => coordFrame (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (Γ (depth b t))
        (Φ (depth b t))) (endTimes b ρ) t)
      (fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (Γ (depth b t))
        ((bif b then (-1 : ℝ) else 1) • derivWithin Γ (Ico 0 ρ) (depth b t))) := fun t ht => by
    rw [← hv t ht]
    exact curveVelocity_coordFrame_within hψ.isFibreChart (uniqueDiffOn_endTimes hρ t ht)
      ((hΓ _ (depth_mem_Ico ht)).comp t
        (hdd t).differentiableAt.differentiableWithinAt fun r hr => depth_mem_Ico hr)
  ext x
  simp only [framedPoints, coordRays, mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, α, β, δ, hα, hβ, rfl⟩
    refine ⟨_, depth_mem_Ico ht, α, β, δ, hα, hβ, tangentPair_ext rfl
      (congrArg (α • · : ModelVec → ModelVec) (hvel t ht)) ?_⟩
    exact congrArg₂ (fun x y : ModelVec => β • x + δ • y) rfl (hvel t ht)
  · rintro ⟨u, hu, α, β, δ, hα, hβ, rfl⟩
    obtain ⟨t, ht, rfl⟩ := exists_mem_endTimes b hρ hu
    refine ⟨t, ht, α, β, δ, hα, hβ, tangentPair_ext rfl
      (congrArg (α • · : ModelVec → ModelVec) (hvel t ht).symm) ?_⟩
    exact congrArg₂ (fun x y : ModelVec => β • x + δ • y) rfl (hvel t ht).symm

end Rays

end Skein.SLnCut
