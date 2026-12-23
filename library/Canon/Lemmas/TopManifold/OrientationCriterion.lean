/-
Orientability of a manifold from an oriented part that carries its first homology.
-/
import Canon.TopManifold.Orientation
import Canon.Lemmas.Covering.LocalCocycle
import Canon.Lemmas.Covering.TwoSheetSection
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.DoubleOrientation

/-!
# An orientability criterion

The generators of the local homology of a manifold without boundary have a monodromy, a
homomorphism from the fundamental group to the units of `ℤ`.  It factors through the first
homology and is trivial on the loops of an open subspace with a consistent choice of generators.
Hence a manifold is orientable as soon as an oriented open subspace carries its first homology.
The interior of a compact manifold with boundary has the homotopy type of the manifold, so the
same holds for compact manifolds with boundary.

## Main results

* `AlgebraicTopology.exists_isLocallyConsistent_of_surjective_homology`: the criterion for
  manifolds without boundary.
* `TopManifold.bijective_homologyMap_compl_boundary`: the interior of a compact manifold has its
  homology.
* `TopManifold.nonempty_orientation_of_surjective_homology`: the criterion for compact manifolds
  with boundary.
-/

open CategoryTheory AlgebraicTopology Set Topology Filter
open scoped unitInterval

namespace AlgebraicTopology

/-- **Orientability from a part carrying the first homology.**  Let `X` be a connected manifold
without boundary and `ι : U → X` an open embedding of a path-connected space which surjective on
the first integral homology.  If `U` has a locally consistent family of generators of its local
homology with coefficients in `R` in the dimension, then so has `X`. -/
theorem exists_isLocallyConsistent_of_surjective_homology {X U : Type} [TopologicalSpace X]
    [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] [TopologicalSpace U]
    [PathConnectedSpace U] {R : Type} [CommRing R] {n : ℕ}
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (ι : C(U, X)) (hι : IsOpenEmbedding ι)
    (hsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)).hom)
    {μ : ∀ w : U, homologyAlong R ({w} : Set U) n} (hgen : ∀ w, Submodule.span R {μ w} = ⊤)
    (hμ : IsLocallyConsistent R n μ) :
    ∃ ν : ∀ x : X, homologyAlong R ({x} : Set X) n,
      (∀ x, Submodule.span R {ν x} = ⊤) ∧ IsLocallyConsistent R n ν := by
  choose e he using hchart
  choose g hg using fun x => homologyAlong.exists_bijective_smul_singleton_of_mem_source R (e x)
    (he x) finrank_euclideanSpace_fin
  choose A hA _ hiso using fun x =>
    homologyAlong.exists_mem_nhds_subset_isIso_restrict R (e x) (he x) (W := univ) univ_mem
  have hbij : ∀ {x y : X} (hy : y ∈ A x), Function.Bijective
      (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom := fun {x y} hy =>
    have := hiso x y hy n
    ConcreteCategory.bijective_of_isIso _
  choose z hz using fun x => (hbij (mem_of_mem_nhds (hA x))).2 (g x)
  -- the unit by which the class spread from `x` differs from the generator at `y`
  have hunit : ∀ x y, ∃ u : Rˣ, ∀ hy : y ∈ A x,
      (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom (z x) = (u : R) • g y := by
    intro x y
    by_cases hy : y ∈ A x
    · have hzx : Function.Bijective fun r : R => r • z x :=
        (bijective_smul_apply_iff _ (hbij (mem_of_mem_nhds (hA x))) (z x)).1
          (by rw [hz x]; exact hg x)
      obtain ⟨u, hu⟩ := (span_singleton_eq_top_iff_exists_units_smul (hg y) _).1
        ((span_singleton_eq_top_iff_bijective_smul (hg y) _).2
          ((bijective_smul_apply_iff _ (hbij hy) (z x)).2 hzx))
      exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose φ hφ using hunit
  have huniq : ∀ (y : X) (u v : Rˣ), (u : R) • g y = (v : R) • g y → u = v := fun y u v h =>
    Units.ext ((hg y).1 h)
  have hcoc : IsLocalCocycle φ := by
    refine ⟨fun x => huniq x _ _ ?_, fun x => ?_⟩
    · rw [← hφ x x (mem_of_mem_nhds (hA x)), hz x, Units.val_one, one_smul]
    filter_upwards [interior_mem_nhds.2 (hA x)] with y hy
    have hAy : A x ∈ 𝓝 y := mem_interior_iff_mem_nhds.1 hy
    have h0 : (homologyAlong.restrict R (singleton_subset_iff.2 (mem_of_mem_nhds hAy)) n).hom
          (z x) =
        (homologyAlong.restrict R (singleton_subset_iff.2 (mem_of_mem_nhds (hA y))) n).hom
          ((φ x y : R) • z y) := by
      rw [map_smul, hz y, hφ x y (mem_of_mem_nhds hAy)]
    filter_upwards [homologyAlong.eventually_restrict_eq_iff R (e y) (he y) hAy (hA y) (z x)
      ((φ x y : R) • z y), hAy, hA y] with w h h₁ h₂
    have h' := (h h₁ h₂).2 h0
    rw [map_smul, hφ x w h₁, hφ y w h₂, smul_smul, ← Units.val_mul] at h'
    exact huniq w _ _ h'
  -- the family of `U`, carried to `X`
  have hpush : ∀ x : X, ∃ a : homologyAlong R ({x} : Set X) n, ∀ w, ι w = x →
      HEq ((homologyAlong.map R ι hι.continuous hι.injective w n).hom (μ w)) a := by
    intro x
    by_cases hx : x ∈ range ι
    · obtain ⟨w, rfl⟩ := hx
      exact ⟨_, fun w' h => by obtain rfl := hι.injective h; rfl⟩
    · exact ⟨0, fun w h => absurd ⟨w, h⟩ hx⟩
  choose ν hν using hpush
  have hνι : ∀ w, (homologyAlong.map R ι hι.continuous hι.injective w n).hom (μ w) = ν (ι w) :=
    fun w => eq_of_heq (hν _ w rfl)
  have hv : ∀ w, ∃ v : Rˣ, ν (ι w) = (v : R) • g (ι w) := fun w =>
    (span_singleton_eq_top_iff_exists_units_smul (hg (ι w)) _).1 (hνι w ▸
      (TopManifold.span_singleton_apply_eq_top_iff _
        (homologyAlong.bijective_map R ι hι w n) _).2 (hgen w))
  choose v hv using hv
  -- so the monodromy is trivial on the loops of `U`
  obtain ⟨w₀⟩ : Nonempty U := inferInstance
  have hloop : ∀ α : FundamentalGroup U w₀,
      hcoc.holonomy (ι w₀) (FundamentalGroup.map ι w₀ α) = 1 := by
    intro α
    induction α using Path.Homotopic.Quotient.ind with | mk α =>
    show hcoc.holonomy (ι w₀) (Path.Homotopic.Quotient.mk (α.map ι.continuous)) = 1
    rw [hcoc.holonomy_eq (α.map ι.continuous) (fun s => v (α s)) fun t => ?_]
    · simp only [α.source, α.target, inv_mul_cancel]
    obtain ⟨V, hV, htV, c, hc⟩ := hμ.exists_of_map_eq ι hι hνι (α t)
    have h0 : (homologyAlong.restrict R
          (singleton_subset_iff.2 (mem_of_mem_nhds (hV.mem_nhds htV))) n).hom c =
        (homologyAlong.restrict R (singleton_subset_iff.2 (mem_of_mem_nhds (hA (ι (α t))))) n).hom
          ((v (α t) : R) • z (ι (α t))) := by
      rw [map_smul, hz, hc _ htV, hv]
    filter_upwards [(ι.continuous.comp α.continuous).continuousAt.eventually
      ((homologyAlong.eventually_restrict_eq_iff R (e (ι (α t))) (he _) (hV.mem_nhds htV)
        (hA (ι (α t))) c ((v (α t) : R) • z (ι (α t)))).and
          (Filter.Eventually.and (p := fun p => p ∈ V) (q := fun p => p ∈ A (ι (α t)))
            (hV.mem_nhds htV) (hA (ι (α t)))))] with s hs
    obtain ⟨h, h₁, h₂⟩ := hs
    have h' := (h h₁ h₂).2 h0
    rw [map_smul, hc _ h₁, hφ _ _ h₂, Function.comp_apply, hv, smul_smul, ← Units.val_mul] at h'
    exact huniq _ _ _ h'
  -- hence trivial, as `U` carries the first homology
  have hhol : ∀ δ : FundamentalGroup X (ι w₀), hcoc.holonomy (ι w₀) δ = 1 := by
    let ψ : (ModuleCat.of ℤ (ULift.{0} ℤ) : ModuleCat ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
    intro δ
    obtain ⟨c, hc⟩ := hsurj (Hurewicz.loopClass ψ (ι w₀) (Additive.ofMul δ))
    obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective ψ w₀ c
    rw [Hurewicz.loopClass_map ψ ι w₀ a, Hurewicz.loopClass_eq_iff] at hc
    have := congrArg (Abelianization.lift (hcoc.holonomy (ι w₀))) hc
    rw [Abelianization.lift_apply_of, Abelianization.lift_apply_of, hloop] at this
    exact this.symm
  -- so the covering has a section, which is a choice of generators
  obtain ⟨s, -, hs⟩ := hcoc.isCoveringMap.exists_continuousMap_section_of_forall_monodromy_eq
    ⟨⟨ι w₀, 1⟩, rfl⟩ fun δ => Subtype.ext (IsLocalCocycle.Total.ext
      (hcoc.isCoveringMap.monodromy δ _).2 (inv_eq_one.1 (hhol δ)))
  refine ⟨fun x => ((s x).value : R) • g x, fun x =>
    (span_singleton_eq_top_iff_exists_units_smul (hg x) _).2 ⟨(s x).value, rfl⟩, fun x => ?_⟩
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hcoc.trans x)
  have hsheet : IsOpen {d : IsLocalCocycle.Total φ |
      d.point ∈ O ∧ d.value = (s x).value * φ x d.point} := by
    rintro ⟨y, h⟩ ⟨hy : y ∈ O, rfl : h = (s x).value * φ x y⟩
    filter_upwards [hOo.mem_nhds hy, hO y hy] with y' hy₁ hy₂
    exact ⟨hy₁, by simp only [hy₂, mul_assoc]⟩
  have hev : ∀ᶠ y in 𝓝 x, (s y).value = (s x).value * φ x y := by
    filter_upwards [s.continuous.continuousAt.preimage_mem_nhds (hsheet.mem_nhds
      (⟨by rw [hs]; exact hxO, by rw [hs, hcoc.self, mul_one]⟩ :
        (s x).point ∈ O ∧ (s x).value = (s x).value * φ x (s x).point))] with y hy
    have h2 : (s y).value = (s x).value * φ x (s y).point := hy.2
    rwa [hs] at h2
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (hev.and (hA x))
  have hVA : V ⊆ A x := fun y hy => (hV y hy).2
  refine ⟨V, hVo, hxV, (homologyAlong.restrict R hVA n).hom (((s x).value : R) • z x),
    fun y hy => ?_⟩
  rw [homologyAlong.restrict_restrict, map_smul, hφ x y (hVA hy), smul_smul, ← Units.val_mul,
    ← (hV y hy).1]

end AlgebraicTopology

namespace TopManifold

variable {n : ℕ} [NeZero n]

/-- The interior is the complement of the boundary. -/
private theorem manifoldInterior_eq_compl (X : Type*) [TopologicalSpace X] :
    manifoldInterior n X = (boundary n X)ᶜ :=
  Set.ext fun _ => ⟨fun h => h, fun h _ => h⟩

/-- The interior of a manifold is open. -/
theorem IsTopologicalManifold.isOpen_manifoldInterior {X : Type} [TopologicalSpace X]
    (hX : IsTopologicalManifold n X) : IsOpen (manifoldInterior n X) := by
  rw [manifoldInterior_eq_compl]
  exact (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).isOpen_compl

/-- Every point of the interior of a manifold lies in a chart of the interior into `ℝⁿ`. -/
theorem IsTopologicalManifold.exists_chart_manifoldInterior {X : Type} [TopologicalSpace X]
    (hX : IsTopologicalManifold n X) (x : ↥(manifoldInterior n X)) :
    ∃ e : OpenPartialHomeomorph ↥(manifoldInterior n X) (EuclideanSpace ℝ (Fin n)),
      x ∈ e.source := by
  rcases hX.2.2 (x : X) with ⟨Φ, h⟩ | ⟨hn, Φ, h, h0⟩
  · refine ⟨Φ.subtypeRestr (s := ⟨manifoldInterior n X, hX.isOpen_manifoldInterior⟩) ⟨x⟩, ?_⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact h
  · exact absurd ⟨Φ, h, h0⟩ (x.2)

/-- **The interior of a compact manifold has its homology**: the inclusion induces bijections of
singular homology. -/
theorem bijective_homologyMap_compl_boundary {X : Type} [TopologicalSpace X] [CompactSpace X]
    (hX : IsTopologicalManifold n X) (A : ModuleCat.{0} ℤ) (k : ℕ) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj A).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(manifoldInterior n X), X)))).hom := by
  obtain ⟨G, hG0, hG1, hG⟩ := exists_push_off_boundary hX
  set F := (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj A
  let i : C(↥(manifoldInterior n X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(X, ↥(manifoldInterior n X)) :=
    ⟨fun x => ⟨G (x, 1), fun {_} => hG1 x⟩, (G.continuous.comp (by fun_prop)).subtype_mk _⟩
  have h₁ : (ContinuousMap.id X).Homotopic (i.comp r) :=
    ⟨{ toFun := fun p => G (p.2, p.1)
       map_zero_left := hG0
       map_one_left := fun _ => rfl }⟩
  have h₂ : (ContinuousMap.id _).Homotopic (r.comp i) :=
    ⟨{ toFun := fun p => ⟨G (p.2.1, p.1), fun {_} => hG _ p.2.2 p.1⟩
       continuous_toFun := (G.continuous.comp (by fun_prop)).subtype_mk _
       map_zero_left := fun x => Subtype.ext (hG0 x)
       map_one_left := fun _ => rfl }⟩
  have e₁ := singularHomologyFunctor_map_eq_of_homotopic A k (f := 𝟙 (TopCat.of X))
    (g := TopCat.ofHom r ≫ TopCat.ofHom i) h₁
  have e₂ := singularHomologyFunctor_map_eq_of_homotopic A k (f := 𝟙 (TopCat.of _))
    (g := TopCat.ofHom i ≫ TopCat.ofHom r) h₂
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp] at e₁ e₂
  have : IsIso (F.map (TopCat.ofHom i)) := ⟨F.map (TopCat.ofHom r), e₂.symm, e₁.symm⟩
  exact ConcreteCategory.bijective_of_isIso (F.map (TopCat.ofHom i))

/-- The interior of a compact connected manifold is path-connected. -/
theorem IsTopologicalManifold.pathConnectedSpace_manifoldInterior {X : Type} [TopologicalSpace X]
    [CompactSpace X] [ConnectedSpace X] (hX : IsTopologicalManifold n X) :
    PathConnectedSpace ↥(manifoldInterior n X) := by
  have := hX.locallyPathConnectedSpace
  have := hX.isOpen_manifoldInterior.locallyPathConnectedSpace
  obtain ⟨G, -, hG, -⟩ := exists_push_off_boundary hX
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have : PreconnectedSpace ↥(manifoldInterior n X) :=
    Subtype.preconnectedSpace (manifoldInterior_eq_compl (n := n) X ▸
      isPreconnected_compl_boundary hX)
  have : ConnectedSpace ↥(manifoldInterior n X) := { toNonempty := ⟨⟨G (x₀, 1), fun {_} => hG x₀⟩⟩ }
  exact pathConnectedSpace_iff_connectedSpace.2 this

/-- **An orientability criterion for compact manifolds with boundary.**  A compact connected
`n`-manifold `W` is orientable as soon as an oriented compact connected `n`-manifold `W₁` has a
map to it which is an open embedding off the boundary and surjective on the first integral
homology. -/
theorem nonempty_orientation_of_surjective_homology {W W₁ : Type} [TopologicalSpace W]
    [TopologicalSpace W₁] [CompactSpace W] [ConnectedSpace W] [CompactSpace W₁]
    [ConnectedSpace W₁] (hW : IsTopologicalManifold n W) (hW₁ : IsTopologicalManifold n W₁)
    (o : Orientation n W₁) (e : C(W₁, W))
    (he : IsOpenEmbedding fun x : ↥(boundary n W₁)ᶜ => e x)
    (hsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e)).hom) :
    Nonempty (Orientation n W) := by
  have := hW.2.1
  have := hW.pathConnectedSpace_manifoldInterior
  have := hW₁.pathConnectedSpace_manifoldInterior
  have := hW.locallyPathConnectedSpace
  have := hW.isOpen_manifoldInterior.locallyPathConnectedSpace
  rw [← manifoldInterior_eq_compl] at he
  -- the map of interiors
  have hmem : ∀ x : ↥(manifoldInterior n W₁), e x ∈ manifoldInterior n W := fun x {_} hx => by
    have h := (mem_boundary_iff_of_isOpenEmbedding he x).1 hx
    rw [boundary_subtype_of_isOpen hW₁.isOpen_manifoldInterior] at h
    exact x.2 h
  let e' : C(↥(manifoldInterior n W₁), ↥(manifoldInterior n W)) :=
    ⟨fun x => ⟨e x, hmem x⟩, by fun_prop⟩
  have he' : IsOpenEmbedding e' :=
    IsOpenEmbedding.of_comp _ hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal he
  set F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  let i : C(↥(manifoldInterior n W), W) := ⟨Subtype.val, continuous_subtype_val⟩
  let i₁ : C(↥(manifoldInterior n W₁), W₁) := ⟨Subtype.val, continuous_subtype_val⟩
  have hsurj' : Function.Surjective (F.map (TopCat.ofHom e')).hom := by
    intro c
    obtain ⟨d, hd⟩ := hsurj ((F.map (TopCat.ofHom i)).hom c)
    obtain ⟨d', rfl⟩ := (bijective_homologyMap_compl_boundary hW₁ _ 1).2 d
    refine ⟨d', (bijective_homologyMap_compl_boundary hW _ 1).1 ?_⟩
    have hc : TopCat.ofHom i₁ ≫ TopCat.ofHom e = TopCat.ofHom e' ≫ TopCat.ofHom i := rfl
    have h := congrArg (fun f => (F.map f).hom d') hc
    simp only [CategoryTheory.Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.symm.trans hd
  -- the classes of the orientation of `W₁`
  have hμ : IsLocallyConsistent ℤ n fun x => (o.toFun x).val := fun x => by
    obtain ⟨Φ, hx, het, r, hr, μB, -, hμB⟩ := o.locally_consistent x
    exact ⟨Φ.symm '' Metric.ball (Φ x) r,
      Φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball (het ▸ subset_univ _),
      ⟨Φ x, Metric.mem_ball_self hr, Φ.left_inv hx⟩, μB, hμB⟩
  obtain ⟨ν, hgen, hν⟩ := exists_isLocallyConsistent_of_surjective_homology
    hW.exists_chart_manifoldInterior e' he' hsurj'
    (μ := fun x => (o.toFun x).val) (fun x => (o.toFun x).span_eq_top) hμ
  refine ⟨⟨fun x => ⟨ν x, hgen x⟩, fun x => ?_⟩⟩
  obtain ⟨Φ₀, hΦ₀⟩ := hW.exists_chart_manifoldInterior x
  obtain ⟨Φ, hx, het⟩ := exists_chart_target_eq_univ Φ₀ hΦ₀
  obtain ⟨r, hr, μB, hB, hμB⟩ :=
    homologyAlong.exists_ball_of_isLocallyConsistent ℤ hν hgen Φ hx
  exact ⟨Φ, hx, het, r, hr, μB, hB, hμB⟩

end TopManifold
