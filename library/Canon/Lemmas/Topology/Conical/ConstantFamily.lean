/-
Open embeddings as constant families.
-/
import Canon.Lemmas.Topology.Conical.Family
import Canon.Lemmas.Topology.Conical.GlobalChart

/-!
# Open embeddings as constant families

A conically smooth open embedding whose inverse is conically smooth in charts is a family of open
embeddings, constant in the parameter. Shrinking the radius is one, of the cone on a finite set
into itself.

## Main results

* `Topology.isOpenEmbeddingFamily_of_inverse`, `Topology.isOpenEmbeddingFamily_const`.
* `Topology.Conical.isOpenEmbeddingFamily_shrink`.
-/

open Set
open scoped NNReal

noncomputable section

namespace Topology

variable {X Y : ConicallySmoothStratifiedSpace}

/-- An open embedding which keeps and reflects the order of the strata and is conically smooth in
charts, as its inverse is, as a constant family. -/
theorem isOpenEmbeddingFamily_of_inverse (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X.carrier → Y.carrier} (hf : IsConicallySmoothInCharts f) (hopen : IsOpenEmbedding f)
    (hle : ∀ x x', Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x') ↔
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x')
    (hinv : ∀ χ ∈ Y.charts, ∀ φ ∈ X.charts,
      ∀ l : EuclideanSpace ℝ (Fin χ.dim) × OpenCone χ.link.carrier →
          EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier,
        EqOn (f ∘ φ.map ∘ l) χ.map (χ.map ⁻¹' (f '' range φ.map)) →
          conicallySmoothLevel.SmoothOn χ.str φ.str (EuclideanSpace ℝ (Fin χ.dim))
            (EuclideanSpace ℝ (Fin φ.dim)) (χ.map ⁻¹' (f '' range φ.map)) l) :
    IsOpenEmbeddingFamily E fun z : E × X.carrier => f z.2 := by
  refine Supplements.isOpenEmbeddingFamily_iff.2 ⟨IsOpenEmbedding.id.prodMap hopen,
    fun w w' _ => hle w.2 w'.2, hf.isConicallySmoothFamilyOn hopen.continuous fun x x' h =>
      le_antisymm ((hle x x').2 h.le) ((hle x' x).2 h.ge), fun k hk χ hχ φ hφ g hg => ?_⟩
  have := Y.str.compactSpace_link hχ
  have : Nonempty X.carrier := ⟨φ.map (0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  let l := Function.invFun φ.map ∘ Function.invFun f ∘ χ.map
  have hl : EqOn (f ∘ φ.map ∘ l) χ.map (χ.map ⁻¹' (f '' range φ.map)) := by
    rintro y ⟨w, hw, hwy⟩
    show f (φ.map (Function.invFun φ.map (Function.invFun f (χ.map y)))) = χ.map y
    rw [← hwy, Function.leftInverse_invFun hopen.injective w, Function.invFun_eq hw]
  have hval : ∀ z ∈ χ.prodMap E ⁻¹'
      (range (fun w : E × X.carrier => (w.1, f w.2)) ∩ k ⁻¹' range φ.map),
      ∃ x ∈ range φ.map, f x = χ.map (z.1.2, z.2) ∧ k (χ.prodMap E z) = x := by
    rintro z ⟨⟨⟨t, x⟩, htx⟩, hz⟩
    have hkx : k (χ.prodMap E z) = x := (congrArg k htx.symm).trans (hk (t, x))
    exact ⟨x, hkx ▸ hz, congrArg Prod.snd htx, hkx⟩
  have h := (hinv χ hχ φ hφ l hl).comp
    (Conical.smoothOn_base χ.str
      (U := χ.prodMap E ⁻¹'
        (range (fun w : E × X.carrier => (w.1, f w.2)) ∩ k ⁻¹' range φ.map))
      (u := fun p : E × EuclideanSpace ℝ (Fin χ.dim) => p.2) isOpen_univ
      contDiff_snd.contDiffOn (mapsTo_univ _ _)) fun z hz => by
        obtain ⟨x, hx, hfx, -⟩ := hval z hz
        exact ⟨x, hx, hfx⟩
  refine h.congr fun z hz => (X.str.isOpenEmbedding_map hφ).injective ((hg hz).trans ?_)
  obtain ⟨x, hx, hfx, hkx⟩ := hval z hz
  show k (χ.prodMap E z) = φ.map (Function.invFun φ.map (Function.invFun f (χ.map (z.1.2, z.2))))
  rw [hkx, ← hfx, Function.leftInverse_invFun hopen.injective x, Function.invFun_eq hx]

/-- A conically smooth open embedding with conically smooth inverse in charts, as a constant
family. -/
theorem isOpenEmbeddingFamily_const (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X.carrier → Y.carrier} (hf : IsConicallySmoothMap f)
    (hopen : IsOpenEmbedding f)
    (hle : ∀ x x', Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x') →
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x')
    (hinv : ∀ χ ∈ Y.charts, ∀ φ ∈ X.charts,
      ∀ l : EuclideanSpace ℝ (Fin χ.dim) × OpenCone χ.link.carrier →
          EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier,
        EqOn (f ∘ φ.map ∘ l) χ.map (χ.map ⁻¹' (f '' range φ.map)) →
          conicallySmoothLevel.SmoothOn χ.str φ.str (EuclideanSpace ℝ (Fin χ.dim))
            (EuclideanSpace ℝ (Fin φ.dim)) (χ.map ⁻¹' (f '' range φ.map)) l) :
    IsOpenEmbeddingFamily E fun z : E × X.carrier => f z.2 := by
  obtain ⟨⟨F, rfl⟩, hcharts⟩ := hf
  refine isOpenEmbeddingFamily_of_inverse E hcharts hopen (fun x x' => ⟨hle x x', fun h => ?_⟩) hinv
  rw [F.comm, F.comm]
  have h' := mem_closure_image F.base.continuous.continuousAt
    (s := {X.toStratifiedSpace.strat x'}) (by rw [IsUpper.closure_singleton]; exact h)
  rwa [image_singleton, IsUpper.closure_singleton] at h'

namespace Conical

open ConicalLevel

/-- Shrinking the radius below `ε` is a family of open embeddings of the cone on a finite set into
itself, constant in the parameter. -/
theorem isOpenEmbeddingFamily_shrink (K : Type) [TopologicalSpace K] [DiscreteTopology K]
    [Finite K] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ} (hε : 0 < ε) :
    IsOpenEmbeddingFamily (X := coneFiniteSet K) (Y := coneFiniteSet K) E
      fun z : E × OpenCone K => shrink ε z.2 := by
  let τ : BasicChart ConicallySmoothStructure (coneFiniteSet K).toStratifiedSpace :=
    ⟨0, finiteStratifiedSpace K, toStructure 2 (finiteLink₂ K), fun z => z.2⟩
  have hτ : τ ∈ (coneFiniteSet K).charts := identityChart_mem_coneFiniteSet K
  have : CompactSpace τ.link.carrier := inferInstanceAs (CompactSpace K)
  have hopen : IsOpenEmbedding (shrink ε : OpenCone K → OpenCone K) := isOpenEmbedding_shrink hε
  have hcomm : ∀ c : OpenCone K, (coneFiniteSet K).toStratifiedSpace.strat (shrink ε c) =
      (coneFiniteSet K).toStratifiedSpace.strat c := fun c => by
    show (finiteStratifiedSpace K).openConeStrat (shrink ε c) =
      (finiteStratifiedSpace K).openConeStrat c
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, ht, rfl⟩
    · rw [shrink_apex]
    · show (if Real.toNNReal (ε / (1 + OpenCone.radius (OpenCone.mk t y))) * t = 0 then _ else _) =
        if t = 0 then _ else _
      rw [if_neg (mul_ne_zero (Real.toNNReal_pos.2 (by positivity)).ne' ht.ne'), if_neg ht.ne']
  let F : StratifiedHom (coneFiniteSet K).toStratifiedSpace.strat
      (coneFiniteSet K).toStratifiedSpace.strat :=
    ⟨⟨shrink ε, hopen.continuous⟩, ContinuousMap.id _, hcomm⟩
  have hmap : IsConicallySmoothMap (X := coneFiniteSet K) (Y := coneFiniteSet K)
      (shrink ε : OpenCone K → OpenCone K) :=
    isConicallySmoothMap_of_cover F rfl fun x =>
      ⟨τ, hτ, τ, hτ, ⟨(0, x), rfl⟩, fun z => (z.1, shrink ε z.2), rfl, smoothOn_shrink τ.str hε⟩
  refine isOpenEmbeddingFamily_const E hmap hopen
    (fun x x' h => (hcomm x).ge.trans (h.trans (hcomm x').le))
    fun χ hχ φ hφ l hl => ?_
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have h₁ := smoothOn_transition (coneFiniteSet K).str hχ hτ (fun y => (0, χ.map y))
    (χ.map ⁻¹' (shrink ε '' range φ.map)) fun y _ => rfl
  have h₂ := smoothOn_expand τ.str (E := EuclideanSpace ℝ (Fin τ.dim)) ε
  have h₃ := smoothOn_transition (coneFiniteSet K).str hτ hφ (Function.invFun φ.map ∘ τ.map)
    (τ.map ⁻¹' range φ.map) fun y hy => Function.invFun_eq hy
  have hval : ∀ y ∈ χ.map ⁻¹' (shrink ε '' range φ.map),
      (OpenCone.radius (χ.map y) : ℝ) < ε ∧ expand ε (χ.map y) ∈ range φ.map := by
    rintro y ⟨w, hw, hwy⟩
    rw [← hwy]
    exact ⟨radius_shrink_lt hε w, (expand_shrink hε w).symm ▸ hw⟩
  refine (h₃.comp (h₂.comp h₁ fun y hy => (hval y hy).1) fun y hy => (hval y hy).2).congr
    fun y hy => ((coneFiniteSet K).str.isOpenEmbedding_map hφ).injective (hopen.injective ?_)
  refine (hl hy).trans ?_
  show χ.map y = shrink ε (φ.map (Function.invFun φ.map (expand ε (χ.map y))))
  rw [Function.invFun_eq (hval y hy).2, shrink_expand (hval y hy).1]

end Conical

end Topology
