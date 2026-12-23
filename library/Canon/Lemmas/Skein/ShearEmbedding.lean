/-
Shears of a thickened surface over an embedding of surfaces: the image of a tangle, of an isotopy
and of the pictures of the defining relations of the stated skein module.
-/
import Canon.Lemmas.Skein.StatedEmbedding
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Shears of a thickened surface

Let `j : S → S'` be a smooth injective orientation-preserving map of surfaces which sends
boundary points to boundary points, and let `g` be a smooth function on `S`.  The *shear*
`(z, h) ↦ (j z, h + g z)` of the thickened surfaces moves every vertical line of `S × ℝ` to a
vertical line of `S' × ℝ` by a translation.  It is a smooth injective orientation-preserving
map, so it carries bands to bands.

A stated tangle of `S` is *shearable* when the images of two different boundary points of it
over one component of the boundary of `S'` have different heights; its image is then a stated
tangle of `S'`.  Two components of the boundary of `S` may lie in one component of the boundary
of `S'`, and the function `g` decides how the ends over them are interleaved.

## Main definitions and statements

* `Skein.shearMap j g`: the shear.
* `Skein.preserves_shearMap`: the shear preserves the orientations of the thickened surfaces.
* `Skein.StatedTangle.IsShearable j g T`, `Skein.StatedTangle.shear`: the image of a stated
  tangle.
* `Skein.StatedTangle.isotopicB_shear`: a smooth family of shears of the tangles of an isotopy
  is an isotopy.
* `Skein.StatedTangle.IsSkeinTriple.shear`, `Skein.StatedTangle.IsTrivialLoopUnion.shear`: the
  images of the pictures of the skein relation and of the trivial loop relation.
* `Skein.StatedTangle.isTrivialArcUnion_shear`, `Skein.StatedTangle.isStateExchange_shear`: the
  images of the pictures of the boundary relations, for a function `g` which is constant on the
  half-disc of the picture.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']

/-- The shear of the thickened surface `S × ℝ` over the map `j : S → S'` by the function `g` on
`S`: the map `(z, h) ↦ (j z, h + g z)` into the thickened surface `S' × ℝ`. -/
def shearMap (j : S → S') (g : S → ℝ) (p : S × ℝ) : S' × ℝ :=
  (j p.1, p.2 + g p.1)

omit [TopologicalSpace S] [TopologicalSpace S'] in
/-- The shear over an injective map is injective. -/
theorem shearMap_injective {j : S → S'} (hj : Function.Injective j) (g : S → ℝ) :
    Function.Injective (shearMap j g) := by
  rintro ⟨z, h⟩ ⟨z', h'⟩ e
  obtain rfl : z = z' := hj (congrArg Prod.fst e)
  have e2 : h + g z = h' + g z := congrArg Prod.snd e
  rw [add_right_cancel e2]

omit [TopologicalSpace S] [TopologicalSpace S'] in
/-- A shear is the shear of `S × ℝ` by the same function followed by the product of the map of
surfaces with the identity of the line. -/
theorem shearMap_eq_comp (j : S → S') (g : S → ℝ) :
    shearMap j g = Prod.map j (id : ℝ → ℝ) ∘ shearMap (id : S → S) g :=
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [FiniteDimensional ℝ E'] [IsManifold I' ∞ S'] in
/-- A family of shears over a smooth map, by functions depending smoothly on a parameter, is
smooth in the parameter and the point. -/
theorem contMDiff_shearMap_family {j : S → S'} (hj : ContMDiff I I' ∞ j) {γ : ℝ → S → ℝ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × S => γ p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I'.prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × S × ℝ => shearMap j (γ p.1) p.2 := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) I ∞ fun p : ℝ × S × ℝ => p.2.1 :=
    contMDiff_fst.comp contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × S × ℝ => p.2.2 :=
    contMDiff_snd.comp contMDiff_snd
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × S × ℝ => γ p.1 p.2.1 :=
    hγ.comp (contMDiff_fst.prodMk h1)
  exact (hj.comp h1).prodMk (h2.add h3)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [FiniteDimensional ℝ E'] [IsManifold I' ∞ S'] in
/-- The shear over a smooth map by a smooth function is smooth. -/
theorem contMDiff_shearMap {j : S → S'} (hj : ContMDiff I I' ∞ j) {g : S → ℝ}
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (shearMap j g) :=
  (hj.comp contMDiff_fst).prodMk (contMDiff_snd.add (hg.comp contMDiff_fst))

/-! ### The shear preserves the orientation -/

section Orientation

variable {g : S → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The differential of a shear of `S × ℝ` by a smooth function is bijective at every point:
the shear by the opposite function is its inverse. -/
theorem bijective_mfderiv_shearMap_id (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (p : S × ℝ) :
    Function.Bijective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (shearMap (id : S → S) g) p) := by
  have hs := contMDiff_shearMap (I := I) (I' := I) contMDiff_id hg
  have hneg : ContMDiff I 𝓘(ℝ, ℝ) ∞ (-g) :=
    (contDiff_neg (𝕜 := ℝ) (F := ℝ)).contMDiff.comp hg
  have hs' := contMDiff_shearMap (I := I) (I' := I) contMDiff_id hneg
  have hd : ∀ q, MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (shearMap (id : S → S) g) q :=
    fun q => hs.mdifferentiableAt (by simp)
  have hd' : ∀ q, MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (shearMap (id : S → S) (-g)) q := fun q => hs'.mdifferentiableAt (by simp)
  have e1 : shearMap (id : S → S) (-g) ∘ shearMap (id : S → S) g = id := by
    funext q
    refine Prod.ext rfl ?_
    show q.2 + g q.1 + -g q.1 = q.2
    ring
  have e2 : shearMap (id : S → S) g ∘ shearMap (id : S → S) (-g) = id := by
    funext q
    refine Prod.ext rfl ?_
    show q.2 + -g q.1 + g q.1 = q.2
    ring
  have e3 : shearMap (id : S → S) (-g) (shearMap (id : S → S) g p) = p := congrFun e1 p
  have c1 := mfderiv_comp p (hd' (shearMap (id : S → S) g p)) (hd p)
  rw [e1, mfderiv_id] at c1
  have c2 := mfderiv_comp (shearMap (id : S → S) g p) (hd (shearMap (id : S → S) (-g)
    (shearMap (id : S → S) g p))) (hd' (shearMap (id : S → S) g p))
  rw [e2, mfderiv_id] at c2
  have k1 : ∀ v, mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (shearMap (id : S → S) (-g))
      (shearMap (id : S → S) g p)
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (shearMap (id : S → S) g) p v) = v :=
    fun v => (DFunLike.congr_fun c1 v).symm
  rw [e3] at c2
  have k2 : ∀ w, mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (shearMap (id : S → S) g) p
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (shearMap (id : S → S) (-g))
        (shearMap (id : S → S) g p) w) = w :=
    fun w => (DFunLike.congr_fun c2 w).symm
  exact ⟨fun v w hvw => (k1 v).symm.trans ((congrArg _ hvw).trans (k1 w)), fun w => ⟨_, k2 w⟩⟩

omit [FiniteDimensional ℝ E] in
/-- A shear of `S × ℝ` commutes with the vertical translations: if it carries an orientation to
another one at a point, both being preserved by the translations, then it does so at every point
of the vertical line through this point. -/
theorem preservesAt_shearMap_id_translate
    {O O₂ : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hO : ∀ a : ℝ, O.Preserves O (Prod.map (id : S → S) fun t : ℝ => t + a))
    (hO₂ : ∀ a : ℝ, O₂.Preserves O₂ (Prod.map (id : S → S) fun t : ℝ => t + a))
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) {p : S × ℝ}
    (hp : O.PreservesAt O₂ (shearMap (id : S → S) g) p) (a : ℝ) :
    O.PreservesAt O₂ (shearMap (id : S → S) g) (p.1, p.2 + a) := by
  have hτ : ∀ b : ℝ, ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : S → S) fun t : ℝ => t + b) := fun b =>
    contMDiff_id.prodMap (contDiff_id.add contDiff_const).contMDiff
  have hs := contMDiff_shearMap (I := I) (I' := I) contMDiff_id hg
  have e : shearMap (id : S → S) g = (Prod.map (id : S → S) fun t : ℝ => t + a) ∘
      (shearMap (id : S → S) g ∘ Prod.map (id : S → S) fun t : ℝ => t + -a) := by
    funext q
    refine Prod.ext rfl ?_
    show q.2 + g q.1 = q.2 + -a + g q.1 + a
    ring
  have eq : Prod.map (id : S → S) (fun t : ℝ => t + -a) (p.1, p.2 + a) = p :=
    Prod.ext rfl (by show p.2 + a + -a = p.2; ring)
  have h1 : O.PreservesAt O (Prod.map (id : S → S) fun t : ℝ => t + -a) (p.1, p.2 + a) :=
    hO (-a) _
  have h2 : O.PreservesAt O₂ (shearMap (id : S → S) g)
      (Prod.map (id : S → S) (fun t : ℝ => t + -a) (p.1, p.2 + a)) := by
    rw [eq]
    exact hp
  have h3 := h2.comp h1 (hs.mdifferentiableAt (by simp)) ((hτ (-a)).mdifferentiableAt (by simp))
  have h4 := (hO₂ a _).comp h3 ((hτ a).mdifferentiableAt (by simp))
    ((hs.comp (hτ (-a))).mdifferentiableAt (by simp))
  rw [e]
  exact h4

/-- **A shear of the thickened surface preserves its orientation.**  The shear
`(z, h) ↦ (z, h + g z)` of `S × ℝ` by a smooth function `g` preserves the orientation of the
thickened surface: it is the square of the shear by `g / 2`, which commutes with the vertical
translations and so preserves or reverses the orientation at both points of a vertical line at
which it is applied. -/
theorem preserves_shearMap_id (o : Manifold.Orientation I S) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
    (thickenedOrientation o).Preserves (thickenedOrientation o) (shearMap (id : S → S) g) := by
  intro p
  set k : S → ℝ := fun z => g z / 2 with hk
  have hks : ContMDiff I 𝓘(ℝ, ℝ) ∞ k :=
    (contDiff_id.div_const (2 : ℝ)).contMDiff.comp hg
  have e : shearMap (id : S → S) g = shearMap (id : S → S) k ∘ shearMap (id : S → S) k := by
    funext q
    refine Prod.ext rfl ?_
    show q.2 + g q.1 = q.2 + g q.1 / 2 + g q.1 / 2
    ring
  have hτ : ∀ a : ℝ, (thickenedOrientation o).Preserves (thickenedOrientation o)
      (Prod.map (id : S → S) fun t : ℝ => t + a) := fun a =>
    thickenedOrientation_preserves_prodMap_id o (differentiable_id.add_const a) fun t => by
      rw [deriv_add_const, deriv_id'']
      exact one_pos
  have hτ' : ∀ a : ℝ, (-thickenedOrientation o).Preserves (-thickenedOrientation o)
      (Prod.map (id : S → S) fun t : ℝ => t + a) := fun a =>
    Manifold.Orientation.preserves_neg_neg_iff.2 (hτ a)
  have hd : ∀ q, MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (shearMap (id : S → S) k) q :=
    fun q => (contMDiff_shearMap (I := I) (I' := I) contMDiff_id hks).mdifferentiableAt (by simp)
  rw [e]
  rcases Manifold.Orientation.preservesAt_or_neg (thickenedOrientation o) (thickenedOrientation o)
    (bijective_mfderiv_shearMap_id hks p) with h1 | h1
  · have h2 := preservesAt_shearMap_id_translate hτ hτ hks h1 (k p.1)
    exact Manifold.Orientation.PreservesAt.comp (f := shearMap (id : S → S) k) h2 h1 (hd _) (hd _)
  · have h2 := preservesAt_shearMap_id_translate hτ hτ' hks h1 (k p.1)
    have h3 : (-thickenedOrientation o).PreservesAt (thickenedOrientation o)
        (shearMap (id : S → S) k) (shearMap (id : S → S) k p) := by
      have h := Manifold.Orientation.preservesAt_neg_neg_iff.2 h2
      rwa [Manifold.Orientation.neg_neg] at h
    exact Manifold.Orientation.PreservesAt.comp (f := shearMap (id : S → S) k) h3 h1 (hd _) (hd _)

end Orientation

namespace IsMarkedEmbedding

variable {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {P : Set S}
  {P' : Set S'} {j : S → S'} {g : S → ℝ}

/-- The shear over an embedding of surfaces by a smooth function preserves the orientations of
the thickened surfaces. -/
theorem preserves_shearMap (h : IsMarkedEmbedding o o' P P' j) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
    (thickenedOrientation o).Preserves (thickenedOrientation o') (shearMap j g) := by
  intro p
  rw [shearMap_eq_comp]
  exact (h.preserves_prodMap _).comp (preserves_shearMap_id o hg p)
    (h.contMDiff_prodMap.mdifferentiableAt (by simp))
    ((contMDiff_shearMap (I := I) (I' := I) contMDiff_id hg).mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The shear over an embedding of surfaces sends a point to a boundary point exactly when the
point is a boundary point. -/
theorem shearMap_mem_boundary_iff (h : IsMarkedEmbedding o o' P P' j) {p : S × ℝ} :
    shearMap j g p ∈ (I'.prod 𝓘(ℝ, ℝ)).boundary (S' × ℝ) ↔
      p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  rw [TangleStack.mem_boundary_prod_real_iff, TangleStack.mem_boundary_prod_real_iff]
  exact h.mem_boundary_iff

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The shear over an embedding of surfaces by a smooth function carries a system of bands of
the thickened surface to a system of bands. -/
theorem isBandSystem_shear (h : IsMarkedEmbedding o o' P P' j) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (hc : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) :
    IsBandSystem (I'.prod 𝓘(ℝ, ℝ)) (fun i => shearMap j g ∘ c i)
      (fun k => shearMap j g ∘ a k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have hs := contMDiff_shearMap h.contMDiff hg
  have hinj := shearMap_injective h.injective g
  refine ⟨h1.comp_of_preserves hs hinj (h.preserves_shearMap hg),
    fun k => hs.comp_contMDiffOn (h2 k), fun k p hp => ?_,
    fun k k' p hp p' hp' heq => h4 k k' p hp p' hp' (hinj heq),
    fun k p hp => h.shearMap_mem_boundary_iff.trans (h5 k p hp), ?_⟩
  · have hd : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) (shearMap j g) (a k p) :=
      hs.mdifferentiableAt (by simp)
    rw [mfderiv_comp_mfderivWithin p hd (((h2 k).mdifferentiableOn (by simp)) p hp)
      (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (injective_mfderiv_of_preserves (h.preserves_shearMap hg) _).comp (h3 k p hp)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (disjoint_image_iff hinj).2 h6

/-- The shear over an embedding of surfaces by a smooth function carries a boundary tangle to a
boundary tangle, if the images of two different boundary points of its bands over one
component of the boundary of the target have different heights. -/
theorem isTangleParam_shear (h : IsMarkedEmbedding o o' P P' j) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (hc : IsTangleParam I (I.boundary S) c a)
    (hsep : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ I.boundary S →
      q.1 ∈ I.boundary S →
      connectedComponentIn (I'.boundary S') (j p.1) =
        connectedComponentIn (I'.boundary S') (j q.1) →
      p.2 + g p.1 = q.2 + g q.1 → p = q) :
    IsTangleParam I' (I'.boundary S') (fun i => shearMap j g ∘ c i)
      (fun k => shearMap j g ∘ a k) := by
  refine ⟨h.isBandSystem_shear hg hc.1, fun k t ht s hs => ?_, fun k t ht s hs s' hs' hss' => ?_,
    ?_⟩
  · have h2 := hc.2.1 k t ht s hs
    exact ⟨h.boundary _ h2.1, congrArg j h2.2⟩
  · have e : (a k (t, s)).1 = (a k (t, s')).1 :=
      (hc.2.1 k t ht s hs).2.trans (hc.2.1 k t ht s' hs').2.symm
    show (a k (t, s)).2 + g (a k (t, s)).1 < (a k (t, s')).2 + g (a k (t, s')).1
    rw [e]
    exact add_lt_add_left (hc.2.2.1 k t ht hs hs' hss') _
  · rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq hheight
    have hpb' := TangleStack.mem_boundary_prod_real_iff.1 (h.shearMap_mem_boundary_iff.1 hpb)
    have hqb' := TangleStack.mem_boundary_prod_real_iff.1 (h.shearMap_mem_boundary_iff.1 hqb)
    rw [hsep p hp q hq hpb' hqb' hpq hheight]

end IsMarkedEmbedding

namespace StatedTangle

variable {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {P : Set S}
  {P' : Set S'} {j : S → S'} {g : S → ℝ} {L : Type*}

variable (I') in
/-- The stated tangle `T` of the surface `S` is *shearable* over the map `j : S → S'` by the
function `g`: the images under the shear `(z, h) ↦ (j z, h + g z)` of two different end points
of `T` that lie over one connected component of the boundary of `S'` have different heights. -/
def IsShearable (j : S → S') (g : S → ℝ) (T : StatedTangle I (I.boundary S) L) : Prop :=
  ∀ p q : S × ℝ, (∃ l, p ∈ T.1.2 l) → (∃ l, q ∈ T.1.2 l) →
    connectedComponentIn (I'.boundary S') (j p.1) =
      connectedComponentIn (I'.boundary S') (j q.1) →
    p.2 + g p.1 = q.2 + g q.1 → p = q

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [FiniteDimensional ℝ E'] [IsManifold I' ∞ S'] in
/-- A parametrisation of a shearable tangle satisfies the hypothesis on the heights of
`Skein.IsMarkedEmbedding.isTangleParam_shear`. -/
theorem IsShearable.of_eq {T : StatedTangle I (I.boundary S) L} (hT : T.IsShearable I' j g)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hB : T.1.1 = bandSystemSet c a)
    (p : S × ℝ) (hp : p ∈ bandSystemSet c a) (q : S × ℝ) (hq : q ∈ bandSystemSet c a)
    (hpb : p.1 ∈ I.boundary S) (hqb : q.1 ∈ I.boundary S)
    (hpq : connectedComponentIn (I'.boundary S') (j p.1) =
      connectedComponentIn (I'.boundary S') (j q.1))
    (hh : p.2 + g p.1 = q.2 + g q.1) : p = q := by
  have key : ∀ x ∈ bandSystemSet c a, x.1 ∈ I.boundary S → ∃ l, x ∈ T.1.2 l := by
    intro x hx hxb
    have hmem : x ∈ T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
      ⟨hB ▸ hx, TangleStack.mem_boundary_prod_real_iff.2 hxb⟩
    rw [← T.iUnion_ends_eq_inter_boundary] at hmem
    exact hmem
  exact hT p q (key p hp hpb) (key q hq hqb) hpq hh

/-- The image of a shearable stated tangle of the surface `S` under the shear
`(z, h) ↦ (j z, h + g z)` over an embedding of surfaces `j : S → S'` by a smooth function `g`:
the image of its bands and of its labelled ends, a stated tangle of `S'`. -/
def shear (h : IsMarkedEmbedding o o' P P' j) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (T : StatedTangle I (I.boundary S) L) (hT : T.IsShearable I' j g) :
    StatedTangle I' (I'.boundary S') L :=
  ⟨(shearMap j g '' T.1.1, fun l => shearMap j g '' T.1.2 l), by
    obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := T.2
    refine ⟨n, m, fun i => shearMap j g ∘ c i, fun k => shearMap j g ∘ a k, σ,
      h.isTangleParam_shear hg hc (hT.of_eq hB), ?_, ?_⟩
    · rw [TangleStack.bandSystemSet_comp, hB]
    · funext l
      rw [TangleStack.bandEnds_comp, he]⟩

/-- The bands of the image of a stated tangle under a shear. -/
theorem shear_fst (h : IsMarkedEmbedding o o' P P' j) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (T : StatedTangle I (I.boundary S) L) (hT : T.IsShearable I' j g) :
    (T.shear h hg hT).1.1 = shearMap j g '' T.1.1 :=
  rfl

/-- The ends with a given label of the image of a stated tangle under a shear. -/
theorem shear_snd (h : IsMarkedEmbedding o o' P P' j) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (T : StatedTangle I (I.boundary S) L) (hT : T.IsShearable I' j g) (l : L) :
    (T.shear h hg hT).1.2 l = shearMap j g '' T.1.2 l :=
  rfl

/-- The image under a shear of a stated tangle given by a parametrisation is given by the
composed parametrisation. -/
theorem shear_eq_of_eq (h : IsMarkedEmbedding o o' P P' j) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {T : StatedTangle I (I.boundary S) L} (hT : T.IsShearable I' j g) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → L}
    (hB : T.1 = (bandSystemSet c a, bandEnds a σ)) :
    (T.shear h hg hT).1 = (bandSystemSet (fun i => shearMap j g ∘ c i)
      (fun k => shearMap j g ∘ a k), bandEnds (fun k => shearMap j g ∘ a k) σ) := by
  refine Prod.ext ?_ (funext fun l => ?_)
  · rw [shear_fst, hB]
    exact (TangleStack.bandSystemSet_comp _ c a).symm
  · rw [shear_snd, hB]
    exact (TangleStack.bandEnds_comp _ a σ l).symm

/-- **A smooth family of shears of the tangles of an isotopy is an isotopy.**  Let `c u`, `a u`
be a smooth family of parametrised tangles of `S` and `γ u` a family of functions on `S`,
smooth in the parameter and the point, such that for every `u ∈ [0, 1]` the images under the
shear by `γ u` of two different boundary points of the bands over one component of the boundary
of `S'` have different heights.  Then the image of the first tangle under the shear by
`g₀ = γ 0` is isotopic to the image of the last tangle under the shear by `g₁ = γ 1`. -/
theorem isotopicB_shear (h : IsMarkedEmbedding o o' P P' j) {γ : ℝ → S → ℝ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × S => γ p.1 p.2) {g₀ g₁ : S → ℝ}
    (hg₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ g₀) (hg₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ g₁) (e₀ : γ 0 = g₀)
    (e₁ : γ 1 = g₁) {T T' : StatedTangle I (I.boundary S) L} (hT : T.IsShearable I' j g₀)
    (hT' : T'.IsShearable I' j g₁) {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → L}
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S) (c u) (a u))
    (h0 : T.1 = (bandSystemSet (c 0) (a 0), bandEnds (a 0) σ))
    (h1 : T'.1 = (bandSystemSet (c 1) (a 1), bandEnds (a 1) σ))
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSystemSet (c u) (a u),
      ∀ q ∈ bandSystemSet (c u) (a u), p.1 ∈ I.boundary S → q.1 ∈ I.boundary S →
      connectedComponentIn (I'.boundary S') (j p.1) =
        connectedComponentIn (I'.boundary S') (j q.1) →
      p.2 + γ u p.1 = q.2 + γ u q.1 → p = q) :
    (T.shear h hg₀ hT).IsotopicB (T'.shear h hg₁ hT') := by
  subst e₀ e₁
  have hfam := contMDiff_shearMap_family h.contMDiff hγ
  have hu : ∀ u : ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ (γ u) := fun u =>
    hγ.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨n, m, fun u i => shearMap j (γ u) ∘ c u i, fun u k => shearMap j (γ u) ∘ a u k, σ,
    ⟨fun i => ?_, fun k => ?_⟩, fun u hu' => h.isTangleParam_shear (hu u) (hpar u hu') (hsep u hu'),
    shear_eq_of_eq h hg₀ hT h0, shear_eq_of_eq h hg₁ hT' h1⟩
  · exact hfam.comp ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.prodMk (hsm.1 i))
  · exact hfam.comp_contMDiffOn
      ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.contMDiffOn.prodMk (hsm.2 k))

/-! ### The pictures of the skein relations -/

/-- A shear carries skein triples to skein triples. -/
theorem IsSkeinTriple.shear (h : IsMarkedEmbedding o o' P P' j) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {Tp T0 Ti : StatedTangle I (I.boundary S) L} (hT : IsSkeinTriple o Tp T0 Ti)
    (hp : Tp.IsShearable I' j g) (h0 : T0.IsShearable I' j g) (hi : Ti.IsShearable I' j g) :
    IsSkeinTriple o' (Tp.shear h hg hp) (T0.shear h hg h0) (Ti.shear h hg hi) := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hc, hTp, hover, hunder⟩, hpb, h0b, hib, hp0, hpi, he0, hei⟩ := hT
  have hs := contMDiff_shearMap h.contMDiff hg
  have hinj := shearMap_injective h.injective g
  have himg : (shearMap j g ∘ φ) '' standardBall = shearMap j g '' (φ '' standardBall) :=
    image_comp _ _ _
  refine ⟨shearMap j g ∘ φ, hφ.comp hs hinj (h.preserves_shearMap hg),
    ⟨n, m, fun i => shearMap j g ∘ c i, fun k => shearMap j g ∘ a k,
      h.isTangleParam_shear hg hc (hp.of_eq hTp), ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shear_fst, hTp, TangleStack.bandSystemSet_comp]
  · rcases hover with ⟨i, t₀, r, e, hr, he, hs'⟩ | ⟨k, t₀, r, e, hr, he, hs'⟩
    · exact Or.inl ⟨i, t₀, r, e, hr, he, fun t ht s hs'' =>
        congrArg (shearMap j g) (hs' t ht s hs'')⟩
    · exact Or.inr ⟨k, t₀, r, e, hr, he, fun t ht s hs'' =>
        ⟨(hs' t ht s hs'').1, (hs' t ht s hs'').2.1,
          congrArg (shearMap j g) (hs' t ht s hs'').2.2⟩⟩
  · rcases hunder with ⟨i, t₀, r, e, hr, he, hs'⟩ | ⟨k, t₀, r, e, hr, he, hs'⟩
    · exact Or.inl ⟨i, t₀, r, e, hr, he, fun t ht s hs'' =>
        congrArg (shearMap j g) (hs' t ht s hs'')⟩
    · exact Or.inr ⟨k, t₀, r, e, hr, he, fun t ht s hs'' =>
        ⟨(hs' t ht s hs'').1, (hs' t ht s hs'').2.1,
          congrArg (shearMap j g) (hs' t ht s hs'').2.2⟩⟩
  · rw [shear_fst, himg, ← image_inter hinj, hpb, image_comp]
  · rw [shear_fst, himg, ← image_inter hinj, h0b, image_comp]
  · rw [shear_fst, himg, ← image_inter hinj, hib, image_comp]
  · rw [shear_fst, shear_fst, himg, ← image_sdiff hinj, ← image_sdiff hinj, hp0]
  · rw [shear_fst, shear_fst, himg, ← image_sdiff hinj, ← image_sdiff hinj, hpi]
  · funext l
    rw [shear_snd, shear_snd, he0]
  · funext l
    rw [shear_snd, shear_snd, hei]

/-- A shear carries the union of a tangle with a trivial loop to the union of the image of the
tangle with a trivial loop. -/
theorem IsTrivialLoopUnion.shear (h : IsMarkedEmbedding o o' P P' j)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) {T T' : StatedTangle I (I.boundary S) L}
    (hT : IsTrivialLoopUnion o T T') (hs : T.IsShearable I' j g) (hs' : T'.IsShearable I' j g) :
    IsTrivialLoopUnion o' (T.shear h hg hs) (T'.shear h hg hs') := by
  obtain ⟨φ, hφ, hdisj, hT', he⟩ := hT
  have hinj := shearMap_injective h.injective g
  refine ⟨shearMap j g ∘ φ,
    hφ.comp (contMDiff_shearMap h.contMDiff hg) hinj (h.preserves_shearMap hg), ?_, ?_, ?_⟩
  · rw [shear_fst, image_comp]
    exact (disjoint_image_iff hinj).2 hdisj
  · rw [shear_fst, shear_fst, hT', image_union, image_comp]
  · funext l
    rw [shear_snd, shear_snd, he]

/-! ### The pictures of the boundary relations -/

omit [TopologicalSpace S] [TopologicalSpace S'] in
/-- The image under a shear of a picture in a chart over which the function of the shear is
constant is the picture in the composed chart, at the heights translated by the constant. -/
theorem image_shearMap_prodMap {ψ : EuclideanHalfSpace 2 → S} (f : ℝ → ℝ) {c₀ : ℝ}
    {A : Set (EuclideanHalfSpace 2 × ℝ)} (hA : ∀ p ∈ A, g (ψ p.1) = c₀) :
    shearMap j g '' (Prod.map ψ f '' A) = Prod.map (j ∘ ψ) (fun t => f t + c₀) '' A := by
  rw [image_image]
  refine image_congr fun p hp => Prod.ext rfl ?_
  show f p.2 + g (ψ p.1) = f p.2 + c₀
  rw [hA p hp]

/-- A change of heights followed by a translation is a change of heights. -/
theorem _root_.Skein.isHeightChange_add_const {f : ℝ → ℝ} (hf : IsHeightChange f) (c₀ : ℝ) :
    IsHeightChange fun t => f t + c₀ := by
  refine ⟨hf.1.add contDiff_const, fun t => ?_⟩
  rw [deriv_add_const]
  exact hf.2 t

/-- The points of the standard trivial arc lie over the standard half-disc. -/
theorem _root_.Skein.fst_mem_standardHalfDisc_of_mem_returnArc
    {p : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ returnArc) : p.1 ∈ standardHalfDisc := by
  have h0 : 0 ≤ p.1.1 0 := p.1.2
  have h1 : 4 * p.1.1 0 = 1 - p.1.1 1 ^ 2 := hp.1
  intro k
  fin_cases k
  · show |p.1.1 0| ≤ 3
    rw [abs_of_nonneg h0]
    nlinarith [sq_nonneg (p.1.1 1)]
  · show |p.1.1 1| ≤ 3
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (p.1.1 1)]

/-- **The image of a trivial arc at the boundary under a shear.**  Let `T'` be the union of the
stated tangle `T` with a trivial arc in the chart `ψ` at the heights given by `f`, and let the
function `g` of the shear have the constant value `c₀` on the half-disc of the chart.  If no end
of the image of `T` lies between the two ends of the image of the arc, then the image of `T'` is
the union of the image of `T` with a trivial arc, in the chart `j ∘ ψ` at the heights
`f + c₀`. -/
theorem isTrivialArcUnion_shear (h : IsMarkedEmbedding o o' P P' j)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) {μ ν : L} {T T' : StatedTangle I (I.boundary S) L}
    (hT : T.IsShearable I' j g) (hT' : T'.IsShearable I' j g) {ψ : EuclideanHalfSpace 2 → S}
    {f : ℝ → ℝ} (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    (hdisj : Disjoint (Prod.map ψ f '' standardHalfBall) T.1.1)
    (hB : T'.1.1 = T.1.1 ∪ Prod.map ψ f '' returnArc)
    (he : T'.1.2 = addEnds T.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν)
    {c₀ : ℝ} (hconst : ∀ x ∈ standardHalfDisc, g (ψ x) = c₀)
    (hno : NoEndBetween I' (shearMap j g '' T.1.1) (j (ψ 0))
      (Prod.map (j ∘ ψ) (fun t => f t + c₀) '' lowerEnd)
      (Prod.map (j ∘ ψ) (fun t => f t + c₀) '' upperEnd)) :
    IsTrivialArcUnion o' μ ν (T.shear h hg hT) (T'.shear h hg hT') := by
  have hinj := shearMap_injective h.injective g
  have hball : ∀ p ∈ standardHalfBall, g (ψ p.1) = c₀ := fun p hp => hconst p.1 hp.1
  refine ⟨j ∘ ψ, fun t => f t + c₀, hψ.mapEmbedding h, isHeightChange_add_const hf c₀,
    ?_, hno, ?_, ?_⟩
  · rw [← image_shearMap_prodMap f hball, shear_fst]
    exact (disjoint_image_iff hinj).2 hdisj
  · rw [shear_fst, shear_fst, hB, image_union,
      image_shearMap_prodMap f fun p hp =>
        hconst p.1 (fst_mem_standardHalfDisc_of_mem_returnArc hp)]
  · funext l
    rw [shear_snd, he, image_addEnds,
      image_shearMap_prodMap f fun p hp => hball p (upperEnd_subset_standardHalfBall hp),
      image_shearMap_prodMap f fun p hp => hball p (lowerEnd_subset_standardHalfBall hp)]
    rfl

/-- **The image of an exchange of states at the boundary under a shear.**  Let `T₁`, `T₂`, `T₃`
be related by an exchange of states in the chart `ψ` at the heights given by `f`, and let the
function `g` of the shear have the constant value `c₀` on the half-disc of the chart.  If no end
of the image of `T₃` lies between the two ends of the images of the strands, then the images of
the three tangles are related by an exchange of states, in the chart `j ∘ ψ` at the heights
`f + c₀`. -/
theorem isStateExchange_shear (h : IsMarkedEmbedding o o' P P' j)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) {μ ν : L} {T₁ T₂ T₃ : StatedTangle I (I.boundary S) L}
    (hT₁ : T₁.IsShearable I' j g) (hT₂ : T₂.IsShearable I' j g) (hT₃ : T₃.IsShearable I' j g)
    {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f)
    (h1 : T₁.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrands ∩ standardHalfBall))
    (h3 : T₃.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endCap ∩ standardHalfBall))
    (h13 : T₁.1.1 \ Prod.map ψ f '' standardHalfBall = T₃.1.1 \ Prod.map ψ f '' standardHalfBall)
    (h21 : T₂.1.1 = T₁.1.1)
    (he1 : T₁.1.2 = addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν)
    (he2 : T₂.1.2 = addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) ν μ)
    {c₀ : ℝ} (hconst : ∀ x ∈ standardHalfDisc, g (ψ x) = c₀)
    (hno : NoEndBetween I' (shearMap j g '' T₃.1.1) (j (ψ 0))
      (Prod.map (j ∘ ψ) (fun t => f t + c₀) '' lowerEnd)
      (Prod.map (j ∘ ψ) (fun t => f t + c₀) '' upperEnd)) :
    IsStateExchange o' μ ν (T₁.shear h hg hT₁) (T₂.shear h hg hT₂) (T₃.shear h hg hT₃) := by
  have hinj := shearMap_injective h.injective g
  have hball : ∀ p ∈ standardHalfBall, g (ψ p.1) = c₀ := fun p hp => hconst p.1 hp.1
  have hB := image_shearMap_prodMap (j := j) f hball
  refine ⟨j ∘ ψ, fun t => f t + c₀, hψ.mapEmbedding h, isHeightChange_add_const hf c₀,
    ?_, ?_, ?_, ?_, hno, ?_, ?_⟩
  · rw [← hB, shear_fst, ← image_inter hinj, h1,
      image_shearMap_prodMap f fun p hp => hball p hp.2]
  · rw [← hB, shear_fst, ← image_inter hinj, h3,
      image_shearMap_prodMap f fun p hp => hball p hp.2]
  · rw [← hB, shear_fst, shear_fst, ← image_sdiff hinj, ← image_sdiff hinj, h13]
  · rw [shear_fst, shear_fst, h21]
  · funext l
    rw [shear_snd, he1, image_addEnds,
      image_shearMap_prodMap f fun p hp => hball p (upperEnd_subset_standardHalfBall hp),
      image_shearMap_prodMap f fun p hp => hball p (lowerEnd_subset_standardHalfBall hp)]
    rfl
  · funext l
    rw [shear_snd, he2, image_addEnds,
      image_shearMap_prodMap f fun p hp => hball p (upperEnd_subset_standardHalfBall hp),
      image_shearMap_prodMap f fun p hp => hball p (lowerEnd_subset_standardHalfBall hp)]
    rfl

end StatedTangle

end Skein
