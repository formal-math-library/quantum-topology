import Canon.Lemmas.MicrolocalSheaf.Assembly.Classes
import Canon.Lemmas.MicrolocalSheaf.Manifold.MicroSupport
import Canon.Lemmas.MicrolocalSheaf.Manifold.LocallyBounded
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Transport of classes of objects along smooth open embeddings

A smooth open embedding pulls covectors back by its differential, and inverse image along it
pulls the micro-support back in this way. Hence membership in a class is local for covers, and a
diffeomorphism induces an equivalence of classes.

## Main statements

* `MicrolocalSheaf.IsSmoothOpenEmbedding.microSupport_derivedPullback`.
* `MicrolocalSheaf.microClass_iff_of_cover`.
* `MicrolocalSheaf.IsSmoothOpenEmbedding.isEquivalenceOn`: equivalences of classes along
  diffeomorphisms.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Set Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace MicrolocalSheaf

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L] [ChartedSpace H'' L]

/-- A `C¹` open embedding with `C¹` inverse on its image. -/
structure IsSmoothOpenEmbedding (g : M → N) : Prop where
  isOpenEmbedding : Topology.IsOpenEmbedding g
  contMDiff : ContMDiff I I' 1 g
  exists_leftInverse : Nonempty M → ∃ r : N → M,
    ContMDiffOn I' I 1 r (range g) ∧ ∀ x, r (g x) = x

/-- The pull back of covectors by the differential of a map. -/
def restrictCovectors (g : M → N) (Γ : Set (Manifold.CotangentBundle I' N)) :
    Set (Manifold.CotangentBundle I M) :=
  {p | ∃ q ∈ Γ, q.proj = g p.proj ∧
    (p.2 : E →L[ℝ] ℝ) = (q.2 : E' →L[ℝ] ℝ).comp (mfderiv I I' g p.proj : E →L[ℝ] E')}

variable {I I'} {g : M → N}

/-- Pull back of covectors is monotone. -/
theorem restrictCovectors_mono {Γ Γ' : Set (Manifold.CotangentBundle I' N)} (h : Γ ⊆ Γ') :
    restrictCovectors I I' g Γ ⊆ restrictCovectors I I' g Γ' :=
  fun _ ⟨q, hq, e⟩ ↦ ⟨q, h hq, e⟩

/-- Pull back of covectors commutes with unions. -/
theorem restrictCovectors_union (Γ Γ' : Set (Manifold.CotangentBundle I' N)) :
    restrictCovectors I I' g (Γ ∪ Γ') =
      restrictCovectors I I' g Γ ∪ restrictCovectors I I' g Γ' := by
  ext p
  constructor
  · rintro ⟨q, hq | hq, h⟩
    exacts [.inl ⟨q, hq, h⟩, .inr ⟨q, hq, h⟩]
  · rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
    exacts [⟨q, .inl hq, h⟩, ⟨q, .inr hq, h⟩]

/-- The zero covectors pull back to the zero covectors. -/
theorem restrictCovectors_zero :
    restrictCovectors I I' g {q | q.2 = 0} = {p | p.2 = 0} := by
  ext p
  constructor
  · rintro ⟨q, hq, -, h⟩
    change (p.2 : E →L[ℝ] ℝ) = 0
    rw [h, show (q.2 : E' →L[ℝ] ℝ) = 0 from hq]
    exact ContinuousLinearMap.zero_comp _
  · intro hp
    exact ⟨⟨g p.proj, 0⟩, rfl, rfl, hp.trans (ContinuousLinearMap.zero_comp _).symm⟩

namespace IsSmoothOpenEmbedding

variable (hg : IsSmoothOpenEmbedding I I' g)
include hg

/-- The differential of a smooth open embedding is surjective. -/
theorem surjective_mfderiv (x : M) :
    Function.Surjective (mfderiv I I' g x : E →L[ℝ] E') := by
  obtain ⟨r, hr, hrg⟩ := hg.exists_leftInverse ⟨x⟩
  have hx : g ∘ r =ᶠ[𝓝 (g x)] id := by
    filter_upwards [hg.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self x)]
    rintro _ ⟨y, rfl⟩
    simp [hrg]
  have h : (mfderiv I I' g x : E →L[ℝ] E').comp (mfderiv I' I r (g x) : E' →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E' := by
    have h := mfderiv_comp (I'' := I') (g x)
      (show MDifferentiableAt I I' g (r (g x)) by
        exact hg.contMDiff.mdifferentiable one_ne_zero _)
      ((hr.contMDiffAt (hg.isOpenEmbedding.isOpen_range.mem_nhds
        (mem_range_self x))).mdifferentiableAt one_ne_zero)
    rw [hx.mfderiv_eq, mfderiv_id, hrg] at h
    exact h.symm
  exact fun v ↦ ⟨_, DFunLike.congr_fun h v⟩

/-- A covector is determined by its pull back. -/
theorem eq_of_restrict {q q' : Manifold.CotangentBundle I' N} {x : M} (hq : q.proj = g x)
    (hq' : q'.proj = g x)
    (h : (q.2 : E' →L[ℝ] ℝ).comp (mfderiv I I' g x : E →L[ℝ] E') =
      (q'.2 : E' →L[ℝ] ℝ).comp (mfderiv I I' g x : E →L[ℝ] E')) : q = q' := by
  refine cotangent_ext (hq.trans hq'.symm) (ContinuousLinearMap.ext fun v ↦ ?_)
  obtain ⟨w, rfl⟩ := hg.surjective_mfderiv x v
  exact DFunLike.congr_fun h w

omit hg in
/-- The inclusion of an open subset is a smooth open embedding. -/
theorem subtypeVal [IsManifold I ∞ M] (U : Opens M) :
    IsSmoothOpenEmbedding I I (Subtype.val : U → M) where
  isOpenEmbedding := U.2.isOpenEmbedding_subtypeVal
  contMDiff := contMDiff_subtype_val
  exists_leftInverse := fun ⟨x₀⟩ ↦ by
    classical
    refine ⟨fun y ↦ if h : y ∈ U then ⟨y, h⟩ else x₀, fun y hy ↦ ?_, fun x ↦ dif_pos x.2⟩
    obtain ⟨x, rfl⟩ := hy
    have h : ContMDiffAt I I ∞ (Subtype.val ∘ fun y ↦ if h : y ∈ U then ⟨y, h⟩ else x₀) (x : M) := by
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [U.2.mem_nhds x.2] with y hy
      exact congrArg Subtype.val (dif_pos (c := y ∈ U) hy)
    rw [ContMDiffAt.subtypeVal_comp_iff] at h
    exact (h.of_le (by simp)).contMDiffWithinAt

omit hg in
/-- A map with a `C¹` inverse is a smooth open embedding. -/
theorem of_inverse {h : N → M} (hgs : ContMDiff I I' 1 g) (hhs : ContMDiff I' I 1 h)
    (h₁ : ∀ x, h (g x) = x) (h₂ : ∀ y, g (h y) = y) : IsSmoothOpenEmbedding I I' g :=
  ⟨(Homeomorph.mk ⟨g, h, h₁, h₂⟩ hgs.continuous hhs.continuous).isOpenEmbedding, hgs,
    fun _ ↦ ⟨h, hhs.contMDiffOn, h₁⟩⟩

/-- Composites of smooth open embeddings. -/
theorem comp {h : L → M} (hh : IsSmoothOpenEmbedding I'' I h) :
    IsSmoothOpenEmbedding I'' I' (g ∘ h) where
  isOpenEmbedding := hg.isOpenEmbedding.comp hh.isOpenEmbedding
  contMDiff := hg.contMDiff.comp hh.contMDiff
  exists_leftInverse hL := by
    obtain ⟨r, hr, hrg⟩ := hg.exists_leftInverse (hL.map h)
    obtain ⟨s, hs, hsh⟩ := hh.exists_leftInverse hL
    refine ⟨s ∘ r, hs.comp (hr.mono (range_comp_subset_range _ _)) ?_, fun x ↦ by simp [hrg, hsh]⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨x, (hrg _).symm⟩

/-- Products of smooth open embeddings. -/
theorem prodMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {A : Type*} [TopologicalSpace A]
    [ChartedSpace G A] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {G' : Type*}
    [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'} {B : Type*} [TopologicalSpace B]
    [ChartedSpace G' B] {h : A → B} (hh : IsSmoothOpenEmbedding J J' h) :
    IsSmoothOpenEmbedding (I.prod J) (I'.prod J') (Prod.map g h) where
  isOpenEmbedding := hg.isOpenEmbedding.prodMap hh.isOpenEmbedding
  contMDiff := hg.contMDiff.prodMap hh.contMDiff
  exists_leftInverse := fun ⟨x⟩ ↦ by
    obtain ⟨r, hr, hrg⟩ := hg.exists_leftInverse ⟨x.1⟩
    obtain ⟨s, hs, hsh⟩ := hh.exists_leftInverse ⟨x.2⟩
    refine ⟨Prod.map r s, ?_, fun x ↦ Prod.ext (hrg x.1) (hsh x.2)⟩
    rw [range_prodMap]
    exact hr.prodMap hs

end IsSmoothOpenEmbedding

/-- The identity is a smooth open embedding. -/
theorem IsSmoothOpenEmbedding.refl : IsSmoothOpenEmbedding I I (id : M → M) :=
  .of_inverse contMDiff_id contMDiff_id (fun _ ↦ rfl) fun _ ↦ rfl

end Embedding

section Bounded

open TopCat.Sheaf.Microlocal

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type u} [Ring k] {X Y Z : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- The stalk of the cohomology of an inverse image. -/
def derivedPullbackHomologyStalkIso (f : X ⟶ Y) (x : X) (i : ℤ) (F : SheafDerived k Y) :
    (moduleStalk k x).obj ((DerivedCategory.homologyFunctor _ i).obj ((derivedPullback k f).obj F)) ≅
      (moduleStalk k (f x)).obj ((DerivedCategory.homologyFunctor _ i).obj F) :=
  (moduleStalk k x).mapIso
    (((TopCat.Sheaf.pullback (ModuleCat.{u} k) f).mapDerivedHomologyIso i).app F) ≪≫
      (pullbackStalkIso f x).app _

/-- An inverse image of a bounded object is bounded. -/
theorem HasBoundedStalks.derivedPullback {F : SheafDerived k Y} (h : HasBoundedStalks F)
    (f : X ⟶ Y) : HasBoundedStalks ((derivedPullback k f).obj F) := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, fun x i hi ↦ (h (f x) i hi).of_iso (derivedPullbackHomologyStalkIso f x i F)⟩

/-- An object bounded on two subspaces that cover is bounded. -/
theorem hasBoundedStalks_of_cover {f : X ⟶ Z} {g : Y ⟶ Z} (hcov : range f ∪ range g = univ)
    {F : SheafDerived k Z} (h₁ : HasBoundedStalks ((derivedPullback k f).obj F))
    (h₂ : HasBoundedStalks ((derivedPullback k g).obj F)) : HasBoundedStalks F := by
  obtain ⟨a, b, h₁⟩ := h₁
  obtain ⟨a', b', h₂⟩ := h₂
  refine ⟨min a a', max b b', fun z i hi ↦ ?_⟩
  rcases (hcov.symm ▸ mem_univ z : z ∈ range f ∪ range g) with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact (h₁ x i (by omega)).of_iso (derivedPullbackHomologyStalkIso f x i F).symm
  · exact (h₂ y i (by omega)).of_iso (derivedPullbackHomologyStalkIso g y i F).symm

end Bounded

section Classes

open TopCat.Sheaf.Microlocal

variable {k : Type u} [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless]
  {L : Type u} [TopologicalSpace L] [ChartedSpace H'' L] [IsManifold I'' 1 L]

/-- Inverse image along a smooth open embedding pulls the micro-support back. -/
theorem IsSmoothOpenEmbedding.microSupport_derivedPullback {f : TopCat.of M ⟶ TopCat.of N}
    (hf : IsSmoothOpenEmbedding I I' f) (F : SheafDerived k (TopCat.of N)) :
    microSupport I ((derivedPullback k f).obj F) =
      restrictCovectors I I' f (microSupport I' F) := by
  ext p
  obtain ⟨r, hr, hrg⟩ := hf.exists_leftInverse ⟨p.proj⟩
  have hgs : MDifferentiableAt I I' f p.proj := hf.contMDiff.mdifferentiable one_ne_zero _
  have hrs : MDifferentiableAt I' I r (f p.proj) :=
    (hr.contMDiffAt (hf.isOpenEmbedding.isOpen_range.mem_nhds
      (mem_range_self _))).mdifferentiableAt one_ne_zero
  have hback : ((covectorTransport I I' f r p).2 : E' →L[ℝ] ℝ).comp
      (mfderiv I I' f p.proj : E →L[ℝ] E') = p.2 := by
    have h : (mfderiv I' I r (f p.proj) : E' →L[ℝ] E).comp
        (mfderiv I I' f p.proj : E →L[ℝ] E') = ContinuousLinearMap.id ℝ E :=
      (mfderiv_comp p.proj hrs hgs).symm.trans
        ((mfderiv_congr (funext hrg : r ∘ f = _root_.id)).trans mfderiv_id)
    exact (ContinuousLinearMap.comp_assoc _ _ _).trans
      ((congrArg ((p.2 : E →L[ℝ] ℝ).comp) h).trans (ContinuousLinearMap.comp_id _))
  refine (mem_microSupport_derivedInverseImage_iff hf.isOpenEmbedding hf.contMDiff hr hrg F p).trans
    ⟨fun h ↦ ⟨_, h, rfl, hback.symm⟩, ?_⟩
  rintro ⟨q, hq, h₁, h₂⟩
  rwa [← hf.eq_of_restrict (x := p.proj) h₁ rfl (h₂.symm.trans hback.symm)]

/-- Inverse image along a smooth open embedding maps a class to the class of the pull back. -/
theorem IsSmoothOpenEmbedding.microClass_derivedPullback {f : TopCat.of M ⟶ TopCat.of N}
    (hf : IsSmoothOpenEmbedding I I' f) {Γ : Set (Manifold.CotangentBundle I' N)}
    {F : SheafDerived k (TopCat.of N)} (hF : microClass I' Γ F) :
    microClass I (restrictCovectors I I' f Γ) ((derivedPullback k f).obj F) := by
  refine ⟨hF.1.derivedPullback f, ?_⟩
  rw [hf.microSupport_derivedPullback, ← restrictCovectors_zero (I := I) (I' := I') (g := f), ← restrictCovectors_union]
  exact restrictCovectors_mono hF.2

/-- A covector of the micro-support over the image is controlled by the pull back. -/
theorem IsSmoothOpenEmbedding.mem_of_restrict_subset {f : TopCat.of M ⟶ TopCat.of N}
    (hf : IsSmoothOpenEmbedding I I' f) {Γ : Set (Manifold.CotangentBundle I' N)}
    {F : SheafDerived k (TopCat.of N)}
    (hF : microClass I (restrictCovectors I I' f Γ) ((derivedPullback k f).obj F))
    {q : Manifold.CotangentBundle I' N} (hq : q ∈ microSupport I' F) (hp : q.proj ∈ range f) :
    q ∈ Γ ∪ {q | q.2 = 0} := by
  obtain ⟨x, hx⟩ := hp
  have h := hF.2
  rw [hf.microSupport_derivedPullback, ← restrictCovectors_zero (I := I) (I' := I') (g := f),
    ← restrictCovectors_union] at h
  obtain ⟨q', hq', h₁, h₂⟩ := h (a := ⟨x, (q.2 : E' →L[ℝ] ℝ).comp
    (mfderiv I I' f x : E →L[ℝ] E')⟩) ⟨q, hq, hx.symm, rfl⟩
  rwa [hf.eq_of_restrict hx.symm h₁ h₂]

/-- Membership in a class is local for covers by two open subspaces. -/
theorem microClass_iff_of_cover {f : TopCat.of M ⟶ TopCat.of N} {g : TopCat.of L ⟶ TopCat.of N}
    (hf : IsSmoothOpenEmbedding I I' f) (hg : IsSmoothOpenEmbedding I'' I' g)
    (hcov : range f ∪ range g = univ) (Γ : Set (Manifold.CotangentBundle I' N))
    (F : SheafDerived k (TopCat.of N)) :
    microClass I' Γ F ↔ microClass I (restrictCovectors I I' f Γ) ((derivedPullback k f).obj F) ∧
      microClass I'' (restrictCovectors I'' I' g Γ) ((derivedPullback k g).obj F) := by
  refine ⟨fun h ↦ ⟨hf.microClass_derivedPullback h, hg.microClass_derivedPullback h⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨hasBoundedStalks_of_cover hcov h₁.1 h₂.1, fun q hq ↦ ?_⟩⟩
  rcases (hcov.symm ▸ mem_univ q.proj : q.proj ∈ range f ∪ range g) with h | h
  exacts [hf.mem_of_restrict_subset h₁ hq h, hg.mem_of_restrict_subset h₂ hq h]

/-- An object in a class over an open subspace is in it over a smaller one. -/
theorem microClass_of_range_subset {f : TopCat.of M ⟶ TopCat.of N} {g : TopCat.of L ⟶ TopCat.of N}
    (hf : IsSmoothOpenEmbedding I I' f) (hg : IsSmoothOpenEmbedding I'' I' g)
    (hsub : range g ⊆ range f) (Γ : Set (Manifold.CotangentBundle I' N))
    {F : SheafDerived k (TopCat.of N)}
    (hF : microClass I (restrictCovectors I I' f Γ) ((derivedPullback k f).obj F)) :
    microClass I'' (restrictCovectors I'' I' g Γ) ((derivedPullback k g).obj F) := by
  refine ⟨?_, fun p hp ↦ ?_⟩
  · obtain ⟨a, b, h⟩ := hF.1
    refine ⟨a, b, fun y i hi ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsub (mem_range_self y)
    have hx' := (h x i hi).of_iso (derivedPullbackHomologyStalkIso f x i F).symm
    rw [hx] at hx'
    exact hx'.of_iso (derivedPullbackHomologyStalkIso g y i F)
  · rw [hg.microSupport_derivedPullback] at hp
    obtain ⟨q, hq, h₁, h₂⟩ := hp
    have hmem : p ∈ restrictCovectors I'' I' g (Γ ∪ {q | q.2 = 0}) :=
      ⟨q, hf.mem_of_restrict_subset hF hq (hsub ⟨_, h₁.symm⟩), h₁, h₂⟩
    rwa [restrictCovectors_union, restrictCovectors_zero] at hmem

/-- A surjective smooth open embedding induces an equivalence of classes. -/
theorem IsSmoothOpenEmbedding.isEquivalenceOn {f : TopCat.of M ⟶ TopCat.of N}
    (hf : IsSmoothOpenEmbedding I I' f) (hs : Function.Surjective f)
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)]
    (Γ : Set (Manifold.CotangentBundle I' N)) :
    (derivedPullback k f).IsEquivalenceOn (microClass I' Γ)
      (microClass I (restrictCovectors I I' f Γ)) where
  mapsTo _ := hf.microClass_derivedPullback
  isHomBijective _ _ _ _ _ :=
    derivedPullback_map_bijective hf.isOpenEmbedding fun x hx ↦ absurd (hs x) hx
  exists_obj F hF := by
    obtain ⟨G, -, ⟨e⟩⟩ := exists_hasStalksIn_extension hf.isOpenEmbedding F
    have hG : microClass I (restrictCovectors I I' f Γ) ((derivedPullback k f).obj G) :=
      (microClass (k := k) I _).prop_of_iso e.symm hF
    exact ⟨G, (microClass_iff_of_cover hf hf (by rw [union_self, hs.range_eq]) Γ G).2 ⟨hG, hG⟩,
      ⟨e⟩⟩

end Classes

end MicrolocalSheaf
