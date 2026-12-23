/-
The value of a quantum trace as a state sum over the disjoint triangles.
-/
import Canon.Lemmas.Skein.SplittingChain
import Canon.Lemmas.Skein.SLnCut.FaceLifts
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse
import Canon.Lemmas.Skein.SLnCut.Transverse
import Canon.Lemmas.Surface.Cut.EdgeGluing
import Canon.Lemmas.Skein.Cut.GluingMaps
import Canon.Lemmas.QuantumTrace.CrossTransverse
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.FlatComparison.PuncturedBordered
import Canon.Lemmas.QuantumTrace.TorusMap
import Canon.Lemmas.QuantumTrace.SLn.SnakeCorner
import Canon.QuantumTrace.SLn.Monodromy
import Canon.QuantumTrace.SLn.Trace

/-!
# The state sum of a quantum trace at `q = 1`

Cutting a triangulated surface along all its interior edges gives disjoint triangles with a map
back to the surface, a cut map along the union of the interior edges.  A web transverse to this
union has lifts, and the value of a quantum trace at an assignment pushed forward from the
triangles is the sum of the values on the lifts.

## Main statements

* `Surface.IdealTriangulation.isCutMap_of_faceMap`: the map from the disjoint triangles is a cut
  map along the interior edges.
* `Skein.exists_triangles_stateSum`: the state sum.
-/

open scoped Manifold ContDiff
open Set Skein

universe u v t

noncomputable section

namespace Surface.IdealTriangulation

section CutMap

variable {S D : Type u} [TopologicalSpace S] [TopologicalSpace D] {F E E₀ : Type*}
  {lam : IdealTriangulation S F E} {τ : IdealTriangulation D F E₀} {pr : D → S}

/-- The union of the interior edges. -/
def interiorWall (lam : IdealTriangulation S F E) : Set S :=
  ⋃ e : {e : E // ¬ lam.IsBoundaryEdge e}, lam.edgeSet e.1

/-- A point is on the interior wall exactly when it is on an interior edge. -/
theorem mem_interiorWall {s : S} :
    s ∈ lam.interiorWall ↔ ∃ e, ¬ lam.IsBoundaryEdge e ∧ s ∈ lam.edgeSet e := by
  simp [interiorWall]

variable [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanHalfSpace 2) D]

/-- The interior edges do not meet the boundary. -/
theorem disjoint_interiorWall_boundary :
    Disjoint lam.interiorWall ((𝓡∂ 2).boundary S) := by
  refine Set.disjoint_left.2 fun s hs hb => ?_
  obtain ⟨e, he, hse⟩ := mem_interiorWall.1 hs
  obtain ⟨e', he', hse'⟩ := mem_boundary_iff.1 hb
  exact he (by_contra fun hne => Set.disjoint_left.1
    (lam.edgeSet_disjoint (fun h : e' = e => hne (h ▸ he'))) hse' hse)

/-- **Disjoint triangles cut the surface along all interior edges.** -/
theorem isCutMap_of_faceMap [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) S} {oD : Manifold.Orientation (𝓡∂ 2) D}
    (hsep : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    (hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ pr) (hpres : oD.Preserves o pr)
    (hcomm : ∀ f x, pr (τ.faceMap f x) = lam.faceMap f x) :
    IsCutMap pr lam.interiorWall := by
  have hbd : ∀ f k, τ.IsBoundaryEdge (τ.side f k) := fun f k =>
    ⟨(f, k), rfl, fun q hq => hsep hq⟩
  have hDbd : ∀ f (p : idealTriangle),
      τ.faceMap f p ∈ (𝓡∂ 2).boundary D ↔ ∃ k, (p : Fin 3 → ℝ) (k + 2) = 0 := fun f p => by
    rw [mem_boundary_iff]
    constructor
    · rintro ⟨e, -, he⟩
      obtain ⟨j, -, hj⟩ := (faceMap_mem_edgeSet_iff _).1 he
      exact ⟨j, hj⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, hbd f k, τ.faceMap_mem_edgeSet hk⟩
  have hwall : ∀ f (p : idealTriangle),
      lam.faceMap f p ∈ lam.interiorWall ↔
        (∃ k, (p : Fin 3 → ℝ) (k + 2) = 0) ∧ lam.faceMap f p ∉ (𝓡∂ 2).boundary S := fun f p => by
    constructor
    · intro h
      obtain ⟨e, -, he⟩ := mem_interiorWall.1 h
      obtain ⟨j, -, hj⟩ := (faceMap_mem_edgeSet_iff _).1 he
      exact ⟨⟨j, hj⟩, Set.disjoint_left.1 disjoint_interiorWall_boundary h⟩
    · rintro ⟨⟨k, hk⟩, hn⟩
      exact mem_interiorWall.2 ⟨_, fun hb => hn (edgeSet_subset_boundary hb
        (lam.faceMap_mem_edgeSet hk)), lam.faceMap_mem_edgeSet hk⟩
  have hglue : ∀ f g (p q : idealTriangle), lam.faceMap f p = lam.faceMap g q →
      (f = g ∧ p = q) ∨ SideGlued lam.side ⟨f, p⟩ ⟨g, q⟩ := fun f g p q h =>
    lam.faceMap_eq_faceMap_iff.1 h
  refine
    { contMDiff := hsm
      injective_mfderiv := fun x => ?_
      surjective := fun s => ?_
      isClosedMap := fun C hC => ?_
      isClosed_wall := ?_
      mem_wall_iff := fun x => ?_
      mem_boundary := fun x hx => ?_
      eq_of_eq := fun x y h => ?_
      fibre_le_two := fun x y z hxy hyz => ?_
      eq_of_mem_component := fun x y h hy => ?_ }
  · obtain ⟨A, hA, -⟩ := hpres x
    intro v w hvw
    exact A.injective (by rw [hA, hA, hvw])
  · obtain ⟨f, p, rfl⟩ := lam.exists_faceMap_eq s
    exact ⟨_, hcomm f p⟩
  · have := lam.finite_faces
    have himg : pr '' C = ⋃ f : F, lam.faceMap f '' (τ.faceMap f ⁻¹' C) := by
      ext s
      simp only [mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨f, p, rfl⟩ := τ.exists_faceMap_eq x
        exact ⟨f, p, hx, (hcomm f p).symm⟩
      · rintro ⟨f, p, hp, rfl⟩
        exact ⟨_, hp, hcomm f p⟩
    rw [himg]
    exact isClosed_iUnion_of_finite fun f =>
      lam.isClosedMap_faceMap _ _ (hC.preimage (τ.continuous_faceMap f))
  · have := lam.finite_edges
    exact isClosed_iUnion_of_finite fun e => lam.isClosed_edgeSet e.1
  · obtain ⟨f, p, rfl⟩ := τ.exists_faceMap_eq x
    rw [hcomm, hwall, hDbd]
  · obtain ⟨f, p, rfl⟩ := τ.exists_faceMap_eq x
    rw [hcomm] at hx
    obtain ⟨e, -, he⟩ := mem_boundary_iff.1 hx
    obtain ⟨j, -, hj⟩ := (faceMap_mem_edgeSet_iff _).1 he
    exact (hDbd f p).2 ⟨j, hj⟩
  · obtain ⟨f, p, rfl⟩ := τ.exists_faceMap_eq x
    obtain ⟨g, q, rfl⟩ := τ.exists_faceMap_eq y
    rw [hcomm, hcomm] at h
    rcases hglue f g p q h with ⟨rfl, rfl⟩ | ⟨k, l, hne, hs, hk, -, -, -⟩
    · exact Or.inl rfl
    · rw [hcomm]
      exact Or.inr (mem_interiorWall.2
        ⟨_, fun hb => hne (hb.unique (y₁ := (f, k)) (y₂ := (g, l)) rfl hs.symm),
          lam.faceMap_mem_edgeSet hk⟩)
  · obtain ⟨f, p, rfl⟩ := τ.exists_faceMap_eq x
    obtain ⟨g, q, rfl⟩ := τ.exists_faceMap_eq y
    obtain ⟨h', r, rfl⟩ := τ.exists_faceMap_eq z
    rw [hcomm, hcomm] at hxy hyz
    rcases lam.preimage_le_two (p := ⟨f, p⟩) (q := ⟨g, q⟩) (r := ⟨h', r⟩) hxy hyz with
      e | e | e
    · cases e
      exact Or.inl rfl
    · cases e
      exact Or.inr (Or.inl rfl)
    · cases e
      exact Or.inr (Or.inr rfl)
  · obtain ⟨f, p, rfl⟩ := τ.exists_faceMap_eq x
    obtain ⟨g, q, rfl⟩ := τ.exists_faceMap_eq y
    rw [hcomm, hcomm] at h
    rcases hglue f g p q h with ⟨rfl, rfl⟩ | ⟨k, l, hne, -, hk, hl, -, -⟩
    · rfl
    · rw [connectedComponentIn_boundary_eq (hbd f k) (τ.faceMap_mem_edgeSet hk),
        faceMap_mem_edgeSet_iff] at hy
      obtain ⟨j, hj, hqj⟩ := hy
      obtain rfl := side_unique q.2 hl hqj
      exact absurd (hsep (a₁ := (g, l)) (a₂ := (f, k)) hj).symm hne

end CutMap

end Surface.IdealTriangulation

namespace Skein

/-- Lifts along a composite are the lifts of the lifts, each once. -/
theorem FramedWeb.finsum_lifts_comp {S S₁ D : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁]
    [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] {pr₁ : S₁ → S} {pr' : D → S₁}
    {A₁ : Set S} {A' : Set S₁} (hj₁ : IsCutMap pr₁ A₁) (hj' : IsCutMap pr' A') {n : ℕ}
    {W : FramedWeb (𝓡∂ 2) S n} (hW : (W.lifts pr₁).Nonempty) {M : Type*} [AddCommMonoid M]
    (g : FramedWeb (𝓡∂ 2) D n → M) :
    ∑ᶠ U ∈ W.lifts (pr₁ ∘ pr'), g U = ∑ᶠ U₁ ∈ W.lifts pr₁, ∑ᶠ U ∈ U₁.lifts pr', g U := by
  classical
  have himg : ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
      [IsManifold (𝓡∂ 2) ∞ X] (f : D → X) (V : FramedWeb (𝓡∂ 2) X n),
      V.faceLifts (fun _ : PUnit.{1} => f) = (fun U _ => U) '' V.lifts f := by
    intro X _ _ _ f V
    ext L
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨L PUnit.unit, ⟨(h1 PUnit.unit).1, (h1 PUnit.unit).2.1, (h1 PUnit.unit).2.2,
        fun k x y h e => h2 k PUnit.unit PUnit.unit x y h e⟩, rfl⟩
    · rintro ⟨U, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact ⟨fun _ => ⟨h1, h2, h3⟩, fun k _ _ x y h e => h4 k x y h e⟩
  have hinj : ∀ s : Set (FramedWeb (𝓡∂ 2) D n),
      s.InjOn fun (U : FramedWeb (𝓡∂ 2) D n) (_ : PUnit.{1}) => U :=
    fun s U _ U' _ h => congrFun h PUnit.unit
  have key := FramedWeb.finsum_faceLifts (F := PUnit.{1}) (pr := pr₁)
    (χ := fun _ => pr₁ ∘ pr') (χ₁ := fun _ => pr') (W := W) (fun _ _ => rfl)
    (fun x => hj₁.contMDiff.mdifferentiableAt (by simp))
    (fun _ x => hj'.contMDiff.mdifferentiableAt (by simp))
    (fun _ p => (hj'.bijective_mfderiv_prodMap p).2) hj₁.mem_boundary
    (fun _ x hx => hj'.mem_boundary x hx)
    (fun a b h => (hj₁.eq_of_eq a b h).imp_right fun ha =>
      ⟨((hj₁.mem_wall_iff a).1 ha).1, ((hj₁.mem_wall_iff b).1 (h ▸ ha)).1⟩)
    (fun y _ => ⟨PUnit.unit, hj'.surjective y⟩) hW (hj₁.finite_lifts W)
    (fun L => g (L PUnit.unit))
  simp only [himg] at key
  rw [finsum_mem_image (hinj _)] at key
  rw [key]
  exact finsum_mem_congr rfl fun U₁ _ => by rw [finsum_mem_image (hinj _)]

namespace FockGoncharovTorus

variable {S S₀ : Type*} [TopologicalSpace S] [TopologicalSpace S₀] {F E E₀ : Type*} [Fintype F]
  {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A] {n : ℕ}
  {lam : Surface.IdealTriangulation S F E} {lam₀ : Surface.IdealTriangulation S₀ F E₀}
  {pr : S₀ → S}

open Classical in
/-- The assignment to the small vertices of a surface which gives each the product of the values
at the vertices over it. -/
def pushValues (hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x)
    (y : lam₀.smallVertices n → Aˣ) (v : lam.smallVertices n) : Aˣ :=
  ∏ v₀ ∈ Finset.univ.filter (fun v₀ => projectVertex hpr v₀ = v), y v₀

/-- Cutting and evaluation commute. -/
theorem eval_cutting (hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x)
    (y : lam₀.smallVertices n → Aˣ) (a : FockGoncharovTorus R (1 : Rˣ) lam n) :
    eval y (cutting (1 : Rˣ) hpr n a) = eval (pushValues hpr y) a := by
  classical
  suffices (eval y).comp (cutting (1 : Rˣ) hpr n) = eval (pushValues hpr y) from
    DFunLike.congr_fun this a
  refine QuantumTorus.algHom_ext fun k => ?_
  rw [AlgHom.comp_apply, cutting, QuantumTorus.lift_e, eval_e, eval_e]
  refine congrArg Units.val ?_
  rw [← Finset.prod_fiberwise Finset.univ (projectVertex hpr)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [pushValues, ← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun v₀ hv => by rw [(Finset.mem_filter.1 hv).2]

/-- Pushing values forward twice. -/
theorem pushValues_comp {S₁ : Type*} [TopologicalSpace S₁] {E₁ : Type*}
    {lam₁ : Surface.IdealTriangulation S₁ F E₁} {pr' : S₀ → S₁} {pr₁ : S₁ → S}
    (h' : ∀ f x, pr' (lam₀.faceMap f x) = lam₁.faceMap f x)
    (h₁ : ∀ f x, pr₁ (lam₁.faceMap f x) = lam.faceMap f x)
    (h : ∀ f x, (pr₁ ∘ pr') (lam₀.faceMap f x) = lam.faceMap f x)
    (y : lam₀.smallVertices n → Aˣ) :
    pushValues h₁ (pushValues h' y) = pushValues h y := by
  classical
  funext v
  simp only [pushValues]
  rw [Finset.prod_comm' (t' := Finset.univ.filter fun v₀ => projectVertex h v₀ = v)
    (s' := fun v₀ => {projectVertex h' v₀})]
  · simp
  · intro v₁ v₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.symm, by rw [← h1, ← h2]; rfl⟩
    · rintro ⟨h2, h1⟩
      exact ⟨by rw [h2, ← h1]; rfl, h2.symm⟩

end FockGoncharovTorus

open Surface IdealTriangulation FockGoncharovTorus

/-- **The state sum.**  Given splitting homomorphisms, a quantum trace takes on a web transverse to
the interior edges, at values pushed forward from the disjoint triangles, the sum of its values
on the lifts. -/
theorem exists_triangles_stateSum {n : ℕ} (hn : 0 < n) {R : Type} [CommRing R]
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀]
      (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (a b : Set S₀) (pr : S₀ → S), IsPuncturedBordered o → IsEdgeGluing o₀ o a b pr →
      ∃! θ : StatedSLnSkein n o R ((1 : Rˣ) ^ n) →ₐ[R] StatedSLnSkein n o₀ R ((1 : Rˣ) ^ n),
        StatedSLnSkein.IsSplittingHom a b pr θ)
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o R ((1 : Rˣ) ^ n) →ₐ[R] FockGoncharovTorus R (1 : Rˣ) lam n))
    (hTr : IsSLnQuantumTrace n 1 Tr) {F : Type v} [Fintype F]
    (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type t)
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ (D : Type u) (_ : TopologicalSpace D) (_ : ChartedSpace (EuclideanHalfSpace 2) D)
      (_ : IsManifold (𝓡∂ 2) ∞ D) (oD : Manifold.Orientation (𝓡∂ 2) D) (E₀ : Type t)
      (τ : Surface.IdealTriangulation D F E₀) (hτ : τ.IsSmooth (𝓡∂ 2) oD) (pr : D → S)
      (hpr : ∀ f x, pr (τ.faceMap f x) = lam.faceMap f x),
      Function.Injective (fun p : F × Fin 3 => τ.side p.1 p.2) ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ pr ∧ oD.Preserves o pr ∧
      ∀ (y : τ.smallVertices n → Rˣ) (W : FramedWeb (𝓡∂ 2) S n),
        W.IsTransverse lam.interiorWall →
        eval (pushValues hpr y) (Tr S o F E lam h (StatedSLnSkein.mk o R ((1 : Rˣ) ^ n) W)) =
          ∑ᶠ U ∈ W.lifts pr,
            eval y (Tr D oD F E₀ τ hτ (StatedSLnSkein.mk oD R ((1 : Rˣ) ^ n) U)) := by
  revert h
  intro h
  induction S, o, E, lam, h using induction_selfGluing_faceMap_eq_id with
  | base S o E lam h hsep =>
    refine ⟨S, inferInstance, inferInstance, inferInstance, o, E, lam, h, id, fun _ _ => rfl, hsep,
      contMDiff_id, o.preserves_diffeomorph_refl, fun y W hW => ?_⟩
    have hpush : pushValues (lam := lam) (lam₀ := lam) (pr := id) (fun _ _ => rfl) y = y := by
      classical
      funext v
      rw [pushValues, Finset.prod_eq_single v]
      · intro v₀ hv₀ hne
        exact absurd (Finset.mem_filter.1 hv₀).2 hne
      · intro hv
        refine absurd (Finset.mem_filter.2 ⟨Finset.mem_univ v, ?_⟩) hv
        rfl
    have hmapId : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
        tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map id id) x = x := by
      rintro ⟨q, v, w⟩
      simp only [Prod.map_id, tangentPairMap, mfderiv_id]
      rfl
    have hpre : ∀ A : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
        tangentPairMap (Prod.map id id) ⁻¹' A = A := fun A => Set.ext fun x => by
      rw [mem_preimage, hmapId]
    have hlift : W.lifts id = {W} := by
      ext U
      constructor
      · rintro ⟨h1, h2, h3, -⟩
        refine Set.mem_singleton_iff.2 (FramedWeb.ext ?_ ?_ (funext fun k => ?_))
        · rw [h1, hpre]
        · simpa using h2
        · ext p
          exact ⟨fun hp => (h3 k p (U.states_subset hp).2).1 hp,
            fun hp => (h3 k p (W.states_subset hp).2).2 hp⟩
      · rintro rfl
        refine ⟨?_, by simp, fun k p _ => Iff.rfl, fun k x y h e => ?_⟩
        · rw [hpre]
        · obtain rfl : x = y := e
          exact Iff.rfl
    rw [hpush, hlift, finsum_mem_singleton]
  | step S₁ S o₁ o E₁ E lam₁ lam h₁ h G hG hG' hid ih =>
    obtain ⟨D, _, _, _, oD, E₀, τ, hτ, pr', hpr', hsep, hsm', hpres', hsum⟩ := ih
    have hne : Nonempty F := by
      obtain ⟨f, -, -⟩ := lam₁.side_surjective G.edge₁
      exact ⟨f⟩
    have hmap : ∀ f x, G.map (lam₁.faceMap f x) = lam.faceMap f x := fun f x => by
      rw [G.map_faceMap, hid]
      rfl
    have hcomp : ∀ f x, (G.map ∘ pr') (τ.faceMap f x) = lam.faceMap f x := fun f x => by
      rw [Function.comp_apply, hpr', hmap]
    have hpres := hG'.comp hpres' (hG.mdifferentiable (by simp)) (hsm'.mdifferentiable (by simp))
    refine ⟨D, _, _, _, oD, E₀, τ, hτ, G.map ∘ pr', hcomp, hsep, hG.comp hsm', hpres,
      fun y W hW => ?_⟩
    have := τ.t2Space
    have := lam₁.t2Space
    have hEG := G.isEdgeGluing hG hG' h₁.isPuncturedBordered
    obtain ⟨θ, hθ, -⟩ := hsplit S S₁ o o₁ _ _ G.map h.isPuncturedBordered hEG
    have hj₁ := G.isCutMap hG fun x => by
      obtain ⟨A, hA, -⟩ := hG' x
      exact fun v w hvw => A.injective (by rw [hA, hA, hvw])
    set e₀ := G.edgeMap G.edge₁ with he₀
    have hsub : lam.edgeSet e₀ ⊆ lam.interiorWall := fun s hs => mem_interiorWall.2
      ⟨e₀, fun hb => ((G.isBoundaryEdge_edgeMap_iff _).1 hb).2.1 rfl, hs⟩
    have hrest : G.map ⁻¹' (lam.interiorWall \ lam.edgeSet e₀) = lam₁.interiorWall := by
      ext z
      simp only [mem_preimage, mem_sdiff, mem_interiorWall]
      constructor
      · rintro ⟨⟨e, he, hze⟩, hz₀⟩
        obtain ⟨f, p, rfl⟩ := lam₁.exists_faceMap_eq z
        rw [hmap] at hze hz₀
        obtain ⟨j, hj, hpj⟩ := (faceMap_mem_edgeSet_iff _).1 hze
        refine ⟨lam₁.side f j, fun hb => ?_, lam₁.faceMap_mem_edgeSet hpj⟩
        have hside : lam.side f j = G.edgeMap (lam₁.side f j) := by
          rw [← G.side_faceMap, hid]
          rfl
        refine he (hj ▸ hside ▸ (G.isBoundaryEdge_edgeMap_iff _).2 ⟨hb, fun h1 => ?_, fun h1 => ?_⟩)
        · exact hz₀ (by rw [he₀, ← h1, ← hside]; exact lam.faceMap_mem_edgeSet hpj)
        · exact hz₀ (by
            rw [he₀, G.edgeMap_edge₁, ← h1, ← hside]
            exact lam.faceMap_mem_edgeSet hpj)
      · rintro ⟨a, ha, hza⟩
        have him : G.map z ∈ lam.edgeSet (G.edgeMap a) := by
          rw [← G.image_edgeSet]
          exact mem_image_of_mem _ hza
        refine ⟨⟨G.edgeMap a, fun hb => ha ((G.isBoundaryEdge_edgeMap_iff _).1 hb).1, him⟩,
          fun hz₀ => ?_⟩
        by_cases hea : G.edgeMap a = e₀
        · rcases (G.edgeMap_eq_iff _ _).1 hea with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
          · exact ha (h1 ▸ G.isBoundaryEdge₁)
          · exact ha (h1 ▸ G.isBoundaryEdge₁)
          · exact ha (h1 ▸ G.isBoundaryEdge₂)
        · exact Set.disjoint_left.1 (lam.edgeSet_disjoint hea) him hz₀
    obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs, hT⟩ := hW
    have hfin : IsClosed (lam.interiorWall \ lam.edgeSet e₀) := by
      have := lam.finite_edges
      have : lam.interiorWall \ lam.edgeSet e₀ =
          ⋃ x : {x : E // ¬ lam.IsBoundaryEdge x ∧ x ≠ e₀}, lam.edgeSet x.1 := by
        ext z
        simp only [mem_sdiff, mem_interiorWall, mem_iUnion]
        constructor
        · rintro ⟨⟨x, hx, hzx⟩, hz₀⟩
          exact ⟨⟨x, hx, fun h => hz₀ (h ▸ hzx)⟩, hzx⟩
        · rintro ⟨⟨x, hx, hne'⟩, hzx⟩
          exact ⟨⟨x, hx, hzx⟩, Set.disjoint_left.1 (lam.edgeSet_disjoint hne') hzx⟩
      rw [this]
      exact isClosed_iUnion_of_finite fun x => lam.isClosed_edgeSet x.1
    have hne₁ : (W.lifts G.map).Nonempty :=
      hj₁.lifts_nonempty_of_isTransverseDrawing hn hp (hT.mono hsub hfin) hf hv
    have hcut := congrArg (fun φ => eval (pushValues hpr' y) (φ (StatedSLnSkein.mk o R _ W)))
      (hTr.1 S S₁ o o₁ F E E₁ lam lam₁ h h₁ _ _ G.map hmap θ hθ)
    simp only [AlgHom.comp_apply, eval_cutting, pushValues_comp hpr' hmap hcomp] at hcut
    rw [← hcut, hθ.2 W hne₁, FramedWeb.finsum_lifts_comp hj₁
      (isCutMap_of_faceMap hsep hsm' hpres' hpr') hne₁]
    rw [← AlgHom.comp_apply]
    refine (((eval (pushValues hpr' y)).comp
        (Tr S₁ o₁ F E₁ lam₁ h₁)).toRingHom.toAddMonoidHom.map_finsum_mem _
      (hj₁.finite_lifts W)).trans (finsum_mem_congr rfl fun U₁ hU₁ => ?_)
    refine hsum y U₁ ?_
    rw [← hrest]
    exact hj₁.isTransverse_of_mem_lifts disjoint_interiorWall_boundary
      ⟨nC, nE, c, e, s, hp, hf, hv, hs, hT⟩ hU₁

end Skein
