/-
The vertices at the ends of the two finger moves.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.TorusSphereFree
import Canon.Models.FurtherNotions.GenusOneTriangles.FingerDiscs

/-!
# The vertices of the finger moves

The standard diagram of genus one of the three-sphere and the two diagrams with one circle moved to
a finger, each with the complex structure as its path, are vertices of the system of Floer groups for
every flavour and structure.  Each has one generator and the differential zero.

## Main definitions

* `FurtherNotions.GenusOneTriangles.upperVertex`, `upperImageVertex`: the ends of the move of the upper
  circle.
* `FurtherNotions.GenusOneTriangles.lowerVertex`, `lowerImageVertex`: those of the lower circle.

## Main results

* `FurtherNotions.GenusOneTriangles.chainDifferential_upper`, `chainDifferential_lower`: the
  differentials vanish.
* `FurtherNotions.GenusOneTriangles.subsingleton_upper`, `subsingleton_lower`: there is at most one
  generator.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.CliffordMoves FingerSteps
open StatementNotions.LensInvolution FloerTheory.FingerTriangle
open StabilisationExample (baseSphere torusEmbed)

noncomputable section

namespace FurtherNotions.GenusOneTriangles

/-- The three-sphere with the point `b` as its basepoint. -/
abbrev sphereAt (b : baseSphere.carrier) : BasedThreeManifold := { baseSphere with basepoint := b }

/-- A diagram on the torus whose circles have connected complement is admissible. -/
theorem isAdmissibleFor_of_isPreconnected {D : AnalyticDiagram (Manifold.sphereOrientation 3)}
    (hD : IsPreconnected (univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)))
    (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    D.IsAdmissibleFor f s := by
  have hsc := D.isDiagram.complexStructure
  have key : ∀ φ, Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ →
      ∀ y ∈ (D.lowerBody ∩ D.upperBody) \
        (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
          Manifold3.circleSet fun i => D.inclusion ∘ D.upper i), φ y = 0 := by
    rintro φ hφ y hy
    rw [← hsc.range_eq, ← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp] at hφ hy
    rw [← image_singleton (f := D.inclusion)] at hφ
    obtain ⟨h1, h2, -⟩ := hφ.comp hsc.isEmbedding
    have hb : D.basepoint ∈ univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) := by
      have h := (D.isDiagram.isPointed.basepoint_mem 0).2
      rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_union] at h
      exact ⟨trivial, fun h' => h (mem_image_of_mem _ h')⟩
    obtain ⟨⟨q, -, rfl⟩, hq⟩ := hy
    rw [← image_union] at hq
    exact (h1 _ hb q (hD.subset_connectedComponentIn hb subset_rfl
      ⟨trivial, fun h => hq (mem_image_of_mem _ h)⟩)).trans (h2 _ rfl)
  exact ⟨fun _ φ hφ ⟨y, hy, hne⟩ => absurd (key φ hφ y hy) hne,
    fun _ φ hφ ⟨y, hy, hne⟩ => absurd (key φ hφ y hy) hne⟩

/-- Two circles of the torus with one crossing have one generator. -/
theorem eq_mk_of_mem {α β : Fin 1 → Set AngleTorus} {c : AngleTorus} (h : α 0 ∩ β 0 ⊆ {c})
    {x : SymmetricProductSpace AngleTorus 1} (hx : x ∈ torus α ∩ torus β) :
    x = SymmetricProductSpace.mk fun _ => c := by
  have hc : ∀ {γ : Fin 1 → Set AngleTorus}, ∀ q ∈ torus γ, coordinate q ∈ γ 0 := by
    rintro γ _ ⟨p, hp, rfl⟩
    exact (coordinate_mk p).symm ▸ hp 0
  rw [← mk_coordinate x, show coordinate x = c from h ⟨hc _ hx.1, hc _ hx.2⟩]

/-- The standard circles cross once. -/
theorem inter_standard : range (lowerCircle 0) ∩ range (upperCircle 0) ⊆
    {AngleTorus.mk (Circle.exp π) (Circle.exp π)} := by
  rintro _ ⟨⟨a, rfl⟩, b, hb⟩
  exact Prod.ext (congrArg Prod.fst hb).symm rfl

/-- So do their images under a bijection. -/
theorem inter_twist (τ : AngleTorus ≃ₜ AngleTorus) :
    range (τ ∘ lowerCircle 0) ∩ range (τ ∘ upperCircle 0) ⊆
      {τ (AngleTorus.mk (Circle.exp π) (Circle.exp π))} := by
  rw [range_comp, range_comp, ← image_inter τ.injective, ← image_singleton]
  exact image_mono inter_standard

variable {b : baseSphere.carrier}

/-- The vertex on the standard diagram, pointed for the move of the upper circle, at the complex
structure. -/
def upperVertex (hb : torusEmbed point = b) (f : Flavour) (s : baseSphere.SpinClass) :
    FloerVertex (sphereAt b) f s where
  diagram := upperBase
  path := complexStructurePath upperBase.SymProduct
  inclusion_basepoint := hb
  isAdmissible := isAdmissibleFor_of_isPreconnected isPreconnected_compl_standard f s
  mem_generic := mem_genericPaths_of_const (by norm_num [upperBase, diagramAt])
    hasConstantDiscs_upperBase fun _ => TorusSpheres.isSphereFree _ _ _ _

/-- The vertex on the diagram with the finger of the upper circle, at the complex structure. -/
def upperImageVertex (hb : torusEmbed point = b) (f : Flavour) (s : baseSphere.SpinClass) :
    FloerVertex (sphereAt b) f s where
  diagram := upperImage
  path := complexStructurePath upperImage.SymProduct
  inclusion_basepoint := hb
  isAdmissible := isAdmissibleFor_of_isPreconnected (by
    show IsPreconnected (univ \ (Manifold3.circleSet (fun i => torusTwist ∘ lowerCircle i) ∪
      Manifold3.circleSet fun i => torusTwist ∘ upperCircle i))
    rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, circleSet_torusTwist_lower,
      circleSet_torusTwist_upper]
    exact isPreconnected_compl_finger) f s
  mem_generic := mem_genericPaths_of_const (by norm_num [upperImage, diagramOn])
    hasConstantDiscs_upperImage fun _ => TorusSpheres.isSphereFree _ _ _ _

/-- The vertex on the standard diagram, pointed for the move of the lower circle, at the complex
structure. -/
def lowerVertex (hb : torusEmbed (swap point) = b) (f : Flavour) (s : baseSphere.SpinClass) :
    FloerVertex (sphereAt b) f s where
  diagram := lowerBase
  path := complexStructurePath lowerBase.SymProduct
  inclusion_basepoint := hb
  isAdmissible := isAdmissibleFor_of_isPreconnected isPreconnected_compl_standard f s
  mem_generic := mem_genericPaths_of_const (by norm_num [lowerBase, diagramAt])
    hasConstantDiscs_lowerBase fun _ => TorusSpheres.isSphereFree _ _ _ _

/-- The vertex on the diagram with the finger of the lower circle, at the complex structure. -/
def lowerImageVertex (hb : torusEmbed (swap point) = b) (f : Flavour) (s : baseSphere.SpinClass) :
    FloerVertex (sphereAt b) f s where
  diagram := lowerImage
  path := complexStructurePath lowerImage.SymProduct
  inclusion_basepoint := hb
  isAdmissible := isAdmissibleFor_of_isPreconnected (by
    show IsPreconnected (univ \ (Manifold3.circleSet (fun i => torusTwist' ∘ lowerCircle i) ∪
      Manifold3.circleSet fun i => torusTwist' ∘ upperCircle i))
    rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, circleSet_torusTwist'_lower,
      circleSet_torusTwist'_upper]
    exact isPreconnected_compl_finger') f s
  mem_generic := mem_genericPaths_of_const (by norm_num [lowerImage, diagramOn])
    hasConstantDiscs_lowerImage fun _ => TorusSpheres.isSphereFree _ _ _ _

variable (f : Flavour)

/-- The differential vanishes where all discs are constant. -/
theorem chainDifferential_eq_zero_of_const {X : BasedThreeManifold}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} (n : FloerVertex X f s)
    (hc : HasConstantDiscs n.diagram)
    (hp : n.path = complexStructurePath n.diagram.SymProduct) : n.chainDifferential = 0 := by
  have e : (fun x y : n.diagram.spinGenerators s =>
      levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
        n.diagram.basepoint n.path x.1.1 y.1.1) = fun _ _ _ => 0 := by
    funext x y k
    rw [hp]
    exact levelCount_eq_zero_of_const hc x.1 y.1 k
  change levelDifferential _ f.levels = 0
  rw [e]
  exact Finsupp.lhom_ext fun q r => by simp [levelDifferential]

variable (s : baseSphere.SpinClass)

/-- The differentials at the ends of the move of the upper circle vanish. -/
theorem chainDifferential_upper (hb : torusEmbed point = b) :
    (upperVertex hb f s).chainDifferential = 0 ∧ (upperImageVertex hb f s).chainDifferential = 0 :=
  ⟨chainDifferential_eq_zero_of_const f _ hasConstantDiscs_upperBase rfl,
    chainDifferential_eq_zero_of_const f _ hasConstantDiscs_upperImage rfl⟩

/-- The differentials at the ends of the move of the lower circle vanish. -/
theorem chainDifferential_lower (hb : torusEmbed (swap point) = b) :
    (lowerVertex hb f s).chainDifferential = 0 ∧ (lowerImageVertex hb f s).chainDifferential = 0 :=
  ⟨chainDifferential_eq_zero_of_const f _ hasConstantDiscs_lowerBase rfl,
    chainDifferential_eq_zero_of_const f _ hasConstantDiscs_lowerImage rfl⟩

/-- Circles of the torus with one crossing have at most one generator. -/
theorem subsingleton_of_inter {α β : Fin 1 → Set AngleTorus} {c : AngleTorus} (h : α 0 ∩ β 0 ⊆ {c})
    (A : Set ↥(torus α ∩ torus β)) : Subsingleton A :=
  ⟨fun x y => Subtype.ext (Subtype.ext ((eq_mk_of_mem h x.1.2).trans (eq_mk_of_mem h y.1.2).symm))⟩

/-- The ends of the move of the upper circle have at most one generator. -/
theorem subsingleton_upper (hb : torusEmbed point = b) :
    Subsingleton ((upperVertex hb f s).diagram.spinGenerators s) ∧
      Subsingleton ((upperImageVertex hb f s).diagram.spinGenerators s) :=
  ⟨subsingleton_of_inter inter_standard _, subsingleton_of_inter (inter_twist torusTwist) _⟩

/-- The ends of the move of the lower circle have at most one generator. -/
theorem subsingleton_lower (hb : torusEmbed (swap point) = b) :
    Subsingleton ((lowerVertex hb f s).diagram.spinGenerators s) ∧
      Subsingleton ((lowerImageVertex hb f s).diagram.spinGenerators s) :=
  ⟨subsingleton_of_inter inter_standard _, subsingleton_of_inter (inter_twist torusTwist') _⟩

/-- The generators at the two ends of either move are different points of the torus. -/
theorem not_carries :
    ¬ Carries (Homeomorph.refl AngleTorus) xCorner vCorner ∧
      ¬ Carries (Homeomorph.refl AngleTorus) xCorner lowerVCorner := by
  have key : ∀ {p q : AngleTorus}, Carries (Homeomorph.refl AngleTorus) (single p) (single q) →
      p = q := by
    rintro p q ⟨r, σ, hr, hr'⟩
    exact (congrFun (TorusModel.mk_injective hr) (σ 0)).symm.trans
      (congrFun (TorusModel.mk_injective hr') 0)
  have hne : Circle.exp π ≠ Circle.exp (π - 1) := fun h => by
    have h := congrArg (fun z : Circle => (z : ℂ).re) h
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi, Real.cos_pi_sub,
      neg_inj] at h
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_gt_three])).1 h.symm
    norm_num at this
  exact ⟨fun h => hne (congrArg Prod.fst (key h)), fun h => hne (congrArg Prod.snd (key h))⟩

end FurtherNotions.GenusOneTriangles

end
