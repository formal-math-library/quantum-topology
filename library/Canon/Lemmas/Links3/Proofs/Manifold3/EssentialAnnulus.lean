/-
Essential annuli as maps and as subsets.
-/
import Canon.Bridge.Proofs.Surface.LoopCondition
import Canon.Lemmas.Checks.Manifold3.Proofs.OrientableTwoSided
import Canon.Lemmas.Manifold3.AnnulusBoundaryIncompressible
import Canon.Lemmas.Manifold3.AnnulusCollar
import Canon.Lemmas.Manifold3.BoundaryIncompressiblePath
import Canon.Lemmas.Manifold3.CompactOrientableModels
import Canon.Lemmas.Manifold3.DiameterAnnulus
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.TopBandFamily
import Canon.Published3.Manifold3.EssentialAnnulus

/-!
# Essential annuli as maps and as subsets

The uniqueness of torus decompositions uses parametrised annuli
(`NormalSurfaces.TorusUniqueness.IsEssentialAnnulus`): maps of `S¹ × [0, 1]` with a product
neighbourhood, whose core is injective on fundamental groups and whose spanning arc cannot be
pushed into the boundary.  These are the parametrisations of the two-sided essential annuli
`Published3.IsEssentialAnnulus`.

## Main results

* `Published3.Links.EssentialAnnulus.isEssentialAnnulus_iff`: a map of `S¹ × [0, 1]` is an
  essential annulus of the first kind exactly when it is injective and its range is a two-sided
  essential annulus of the second kind.
* `Published3.Links.EssentialAnnulus.exists_parametrisation_iff`: the two-sided essential annuli of
  the second kind are the ranges of those of the first.
* `Published3.Links.EssentialAnnulus.isEssentialAnnulus_iff_of_orientation`: in a compact
  orientable 3-manifold every annulus is two-sided, and the two notions are the same.
-/

open Set Function Topology TopManifold
open scoped unitInterval

namespace Published3.Links.EssentialAnnulus

variable {X : Type*} [TopologicalSpace X]

/-- An annulus is injective on fundamental groups exactly when its core `z ↦ a (z, 0)` is. -/
theorem injective_map_iff_core (a : C(Circle × I, X)) :
    (∀ z, Injective (FundamentalGroup.map
      (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) z)) ↔
      ∀ p, Injective (FundamentalGroup.map a p) := by
  generalize hj : (ContinuousMap.id Circle |>.prodMk (.const Circle 0) : C(Circle, Circle × I)) = j
  have hj₁ : ∀ z, j z = (z, 0) := fun z => hj ▸ rfl
  constructor
  · intro h p
    refine Canon.fundamentalGroup_map_injective_of_homotopic
      (f := (a.comp j).comp ContinuousMap.fst)
      ⟨{ toFun := fun q => a (q.2.1, q.1 * q.2.2)
         continuous_toFun := by fun_prop
         map_zero_left := fun q => by simp [hj₁]
         map_one_left := fun q => by simp }⟩ fun u v huv => ?_
    have hfst : Injective (FundamentalGroup.map (ContinuousMap.fst : C(Circle × I, Circle)) p) :=
      Canon.fundamentalGroup_map_injective_of_comp (g := j)
        (Canon.fundamentalGroup_map_injective_of_homotopic (f := ContinuousMap.id _)
          ⟨{ toFun := fun q => (q.2.1, unitInterval.symm q.1 * q.2.2)
             continuous_toFun := by fun_prop
             map_zero_left := fun q => by simp
             map_one_left := fun q => by simp [hj₁] }⟩
          (Canon.fundamentalGroup_map_id_injective p))
    exact hfst (h _ (by simpa only [Canon.fundamentalGroup_map_comp_apply] using huv))
  · intro h z u v huv
    have hji : Injective (FundamentalGroup.map j z) :=
      FundamentalGroup.map_injective_of_leftInverse j ContinuousMap.fst
        (fun z => congrArg Prod.fst (hj₁ z)) z
    exact hji (h _ (by simpa only [Canon.fundamentalGroup_map_comp_apply] using huv))

/-- An embedding is injective on fundamental groups exactly when its range is. -/
theorem isPi1Injective_range_iff {A : Type*} [TopologicalSpace A] {f : C(A, X)}
    (hf : IsEmbedding f) :
    Canon.IsPi1Injective (range f) ↔ ∀ p, Injective (FundamentalGroup.map f p) := by
  refine ⟨fun h p => NormalSurfaces.TorusUniqueness.injective_map_of_isPi1Injective_range hf h p,
    fun h => Canon.isPi1Injective_range hf fun p l hl => ?_⟩
  exact Path.Homotopic.Quotient.eq.1
    ((Canon.fundamentalGroup_map_injective_iff f p).1 (h p) (.mk l)
      (Path.Homotopic.Quotient.eq.2 hl))

/-- A two-sided annulus satisfies the loop condition exactly when its core is injective on
fundamental groups. -/
theorem isLoopIncompressible_iff_core (hX : IsTopologicalManifold 3 X) {a : C(Circle × I, X)}
    (ha : IsEmbedding a) (hS : IsProperSubmanifold 3 2 (range a))
    (h2 : Manifold3.IsTwoSided (range a)) :
    Manifold3.IsLoopIncompressible (range a) ↔ ∀ z, Injective (FundamentalGroup.map
      (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) z) := by
  rw [Manifold3.isLoopIncompressible_iff_isPi1Injective_of_isTwoSided hX.toOther
    (hS.isProperlyEmbeddedSurface h2 hX) (h2.toOther hX (hS.isTopologicalManifold hX)),
    isPi1Injective_range_iff ha, injective_map_iff_core]

/-- **Essential annuli as maps and as subsets.**  A map of `S¹ × [0, 1]` into a 3-manifold is an
essential annulus in the sense used for torus decompositions exactly when it is injective and its
range is a two-sided essential annulus. -/
theorem isEssentialAnnulus_iff (hX : IsTopologicalManifold 3 X) (a : C(Circle × I, X)) :
    NormalSurfaces.TorusUniqueness.IsEssentialAnnulus a ↔
      Injective a ∧ Manifold3.IsTwoSided (range a) ∧ IsEssentialAnnulus (range a) := by
  have := hX.t2Space
  constructor
  · rintro ⟨⟨c, hc, hca⟩, -, hcore, harc⟩
    obtain rfl : (⟨fun p => c (p, 0), by fun_prop⟩ : C(Circle × I, X)) = a :=
      ContinuousMap.ext hca
    have ha : IsEmbedding fun p => c (p, 0) := hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    have h2 := Manifold3.isTwoSided_range_of_isOpenEmbedding_real hc
    have hS := Manifold3.isProperSubmanifold_range_annulus hc
      (isCompact_range ha.continuous).isClosed
    refine ⟨ha.injective, h2, ⟨ha.toHomeomorph.symm⟩, hS, range_nonempty _, fun _ =>
      ⟨(isLoopIncompressible_iff_core hX ha hS h2).2 hcore,
        Manifold3.isBoundaryIncompressible_range_annulus hc 1 fun β hβ h =>
          harc β (fun t => ?_) h.symm⟩, fun h => absurd h2 h, hX⟩
    rw [← hX.boundary_eq_other]
    exact hβ (mem_range_self t)
  · rintro ⟨hinj, h2, -, hS, -, hess, -, -⟩
    have ha : IsEmbedding a := (a.continuous.isClosedEmbedding hinj).isEmbedding
    obtain ⟨c, hc, hc₀⟩ := h2.exists_isOpenEmbedding_real (isCompact_range a.continuous)
    have hc' : IsOpenEmbedding fun p : (Circle × I) × ℝ => c (ha.toHomeomorph p.1, p.2) :=
      hc.comp (ha.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
    have hb : ∀ p, a p ∈ boundary 3 X ↔ p.2 = 0 ∨ p.2 = 1 := fun p => by
      rw [← Manifold3.mem_boundary_annulus_iff hc' p.1 p.2, hc₀]
      rfl
    refine ⟨⟨_, hc', fun p => hc₀ _⟩, fun p => by rw [← hX.boundary_eq_other, hb],
      (isLoopIncompressible_iff_core hX ha hS h2).1 (hess h2).1, fun η hη h => ?_⟩
    let α : Path (ha.toHomeomorph (1, 0)) (ha.toHomeomorph (1, 1)) :=
      (Path.refl (1 : Circle)).prod Path.id |>.map ha.toHomeomorph.continuous
    have hα : Injective α := fun s t hst => by
      have h' : ha.toHomeomorph (1, s) = ha.toHomeomorph (1, t) := hst
      exact (Prod.ext_iff.1 (ha.toHomeomorph.injective h')).2
    have h₀ : ha.toHomeomorph (1, 0) ∈ boundary 2 (range a) := by
      rw [hS.boundary_subtype]
      exact (hb (1, 0)).2 (Or.inl rfl)
    have h₁ : ha.toHomeomorph (1, 1) ∈ boundary 2 (range a) := by
      rw [hS.boundary_subtype]
      exact (hb (1, 1)).2 (Or.inr rfl)
    -- the homotopy of the spanning arc into the boundary, as a map of the square
    obtain ⟨K⟩ := h.symm
    let H : C(I × I, X) := ⟨fun p => K (p.2, p.1), K.continuous_toFun.comp continuous_swap⟩
    have hH₀ : ∀ t, H (t, 0) = (α t : X) := fun t => K.map_zero_left t
    have hH₁ : ∀ t, H (t, 1) ∈ boundary 3 X := fun t => by
      rw [hX.boundary_eq_other, show H (t, 1) = η t from K.map_one_left t]
      exact hη t
    have hH : ∀ s, H (0, s) ∈ boundary 3 X ∧ H (1, s) ∈ boundary 3 X := fun s => by
      rw [show H (0, s) = a (1, 0) from K.source s, show H (1, s) = a (1, 1) from K.target s]
      exact ⟨(hb (1, 0)).2 (Or.inl rfl), (hb (1, 1)).2 (Or.inr rfl)⟩
    obtain ⟨H', hH'₀, hH'₁, hH'⟩ : ∃ H' : C(I × I, range a), (∀ t, H' (t, 0) = α t) ∧
        (∀ t, H' (t, 1) ∈ boundary 2 (range a)) ∧
        ∀ s, H' (0, s) ∈ boundary 2 (range a) ∧ H' (1, s) ∈ boundary 2 (range a) := by
      first
        | apply (hess h2).2 α.toContinuousMap
        | apply (hess h2).2
      all_goals first
        | exact hα
        | exact (α.continuous.isClosedEmbedding hα).isEmbedding
        | exact α.continuous
        | exact h₀
        | exact h₁
        | exact ⟨h₀, h₁⟩
        | exact ⟨H, hH₀, hH₁, hH⟩
    -- three sides of the square join the two boundary circles inside the boundary
    obtain ⟨β, hβ₂⟩ : JoinedIn (boundary 2 (range a)) (ha.toHomeomorph (1, 0))
        (ha.toHomeomorph (1, 1)) := by
      have j₀ : JoinedIn (boundary 2 (range a)) (H' (0, 0)) (H' (0, 1)) :=
        ⟨⟨⟨fun s => H' (0, s), by fun_prop⟩, rfl, rfl⟩, fun s => (hH' s).1⟩
      have j₁ : JoinedIn (boundary 2 (range a)) (H' (0, 1)) (H' (1, 1)) :=
        ⟨⟨⟨fun t => H' (t, 1), by fun_prop⟩, rfl, rfl⟩, fun t => hH'₁ t⟩
      have j₂ : JoinedIn (boundary 2 (range a)) (H' (1, 0)) (H' (1, 1)) :=
        ⟨⟨⟨fun s => H' (1, s), by fun_prop⟩, rfl, rfl⟩, fun s => (hH' s).2⟩
      have h' := j₀.trans (j₁.trans j₂.symm)
      rwa [hH'₀ 0, hH'₀ 1, α.source, α.target] at h'
    have hβ : ∀ t, (β t : X) ∈ boundary 3 X := by
      rw [hS.boundary_subtype] at hβ₂
      exact hβ₂
    obtain ⟨t, ht⟩ : (1 / 2 : ℝ) ∈ range fun t => ((ha.toHomeomorph.symm (β t)).2 : ℝ) :=
      mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨0, by simp⟩ ⟨1, by simp; norm_num⟩
    have hβt : a (ha.toHomeomorph.symm (β t)) = β t :=
      congrArg Subtype.val (ha.toHomeomorph.apply_symm_apply (β t))
    rcases (hb _).1 (hβt ▸ hβ t) with h0 | h0 <;> norm_num [h0] at ht

/-- **Essential annuli as subsets.**  A subset of a 3-manifold is a two-sided essential annulus
exactly when it is the range of an essential annulus in the sense used for torus
decompositions. -/
theorem exists_parametrisation_iff (hX : IsTopologicalManifold 3 X) (A : Set X) :
    (∃ a : C(Circle × I, X), NormalSurfaces.TorusUniqueness.IsEssentialAnnulus a ∧ range a = A) ↔
      Manifold3.IsTwoSided A ∧ IsEssentialAnnulus A := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ((isEssentialAnnulus_iff hX a).1 ha).2
  · rintro ⟨h2, hA⟩
    obtain ⟨e⟩ := hA.1
    have hr : range (fun p => (e.symm p : X)) = A := by
      rw [← Function.comp_def, range_comp, e.symm.range_coe, image_univ, Subtype.range_coe]
    exact ⟨⟨fun p => e.symm p, by fun_prop⟩, (isEssentialAnnulus_iff hX _).2
      ⟨Subtype.val_injective.comp e.symm.injective, hr ▸ h2, hr ▸ hA⟩, hr⟩

/-- A space homeomorphic to the annulus `S¹ × [0, 1]` is orientable, as the annulus is a two-sided
surface of the solid torus. -/
theorem nonempty_orientation_of_homeomorph {A : Type} [TopologicalSpace A]
    (e : Circle × I ≃ₜ A) : Nonempty (Orientation 2 A) := by
  obtain ⟨-, hV, o⟩ := Manifold3.CompactOrientableModels.solidTorus
  have hS := Manifold3.BoundaryArcs.isProperSubmanifold_diameterAnnulus
  have h := (Export.isOrientableManifold_iff_orientation le_rfl).2 ⟨hS.isTopologicalManifold hV,
    (Checks.OrientableTwoSided.isTwoSided_iff hV o hS).1
      Manifold3.BoundaryArcs.isTwoSided_diameterAnnulus⟩
  exact ((Export.isOrientableManifold_iff_orientation le_rfl).1 (h.of_homeomorph
    ((Manifold3.BoundaryArcs.diameterAnnulusHomeomorph.trans
      ((Homeomorph.refl _).prodCongr (iccHomeoI (-1) 1 (by norm_num)))).trans e))).2

/-- **Essential annuli in orientable 3-manifolds.**  In a compact orientable 3-manifold every
annulus is two-sided, so a map of `S¹ × [0, 1]` is an essential annulus in the sense used for torus
decompositions exactly when it is injective and its range is an essential annulus. -/
theorem isEssentialAnnulus_iff_of_orientation {X : Type} [TopologicalSpace X] [CompactSpace X]
    (hX : IsTopologicalManifold 3 X) (o : Orientation 3 X) (a : C(Circle × I, X)) :
    NormalSurfaces.TorusUniqueness.IsEssentialAnnulus a ↔
      Injective a ∧ IsEssentialAnnulus (range a) := by
  rw [isEssentialAnnulus_iff hX]
  refine and_congr_right fun _ => and_iff_right_of_imp fun ⟨⟨e⟩, hS, _⟩ => ?_
  obtain ⟨oS⟩ := nonempty_orientation_of_homeomorph e.symm
  exact Checks.OrientableTwoSided.isTwoSided_of_orientation hX o hS oS

end Published3.Links.EssentialAnnulus
