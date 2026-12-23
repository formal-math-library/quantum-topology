/-
Bordisms of dimension 1|1 whose ends are mapped to them on small neighbourhoods.
-/
import Canon.Lemmas.Supergeometry.Line.BordismOver
import Canon.Lemmas.Supergeometry.Line.SubBordism

/-!
# Small neighbourhoods of the ends of a bordism

The maps from neighbourhoods of its two objects to a bordism may be restricted to smaller
neighbourhoods, if the bordism is made smaller outside of its core as well. So a bordism over a
manifold is isomorphic to one in which these maps respect the maps to the manifold wherever they are
defined.

## Main definitions

* `Supermanifold.LineBordism.restrictEnds`: a bordism with smaller neighbourhoods of its ends.

## Main results

* `Supermanifold.LineBordism.Over.exists_compatible`: the bordisms over a manifold.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

variable {M N : Supermanifold.{u}}

/-- The morphism `φ` on the smaller open subset `U`. -/
def LocalHom.restrict (φ : LocalHom M N) {U : Opens M.space} (h : U ≤ φ.domain) : LocalHom M N :=
  ⟨U, φ.map.comp (M.inclusion h)⟩

theorem LocalHom.image_restrict (φ : LocalHom M N) {U : Opens M.space} (h : U ≤ φ.domain)
    (A : Set M.space) : (φ.restrict h).image A = φ.image (U ∩ A) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.1, h x.2⟩, ⟨x.2, hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x.1, hx.1⟩, hx.2, rfl⟩

theorem LocalHom.restrict_agreeNear (φ : LocalHom M N) {U : Opens M.space} (h : U ≤ φ.domain)
    {A : Set M.space} (hA : A ⊆ U) : (φ.restrict h).AgreeNear A φ :=
  ⟨U, le_rfl, h, hA, congrArg φ.map.comp (inclusion_comp_inclusion le_rfl h)⟩

theorem LocalHom.incl_comp_toSub_comp_restrict {φ : LocalHom M N} {W : Opens N.space}
    {U : Opens M.space} (h : U ≤ ((toSub W).comp φ).domain) (h' : U ≤ φ.domain) :
    (N.incl W).comp (((toSub W).comp φ).restrict h).map = (φ.restrict h').map := by
  have hd : ((toSub W).comp φ).domain ≤ φ.domain := fun _ h => (mem_domain_comp.1 h).1
  have e : (N.incl W).comp ((toSub W).comp φ).map = φ.map.comp (M.inclusion hd) :=
    incl_comp_lift _ _
  calc (N.incl W).comp (((toSub W).comp φ).map.comp (M.inclusion h))
      = ((N.incl W).comp ((toSub W).comp φ).map).comp (M.inclusion h) := (Hom.comp_assoc _ _ _).symm
    _ = φ.map.comp (M.inclusion h') := by rw [e, Hom.comp_assoc, inclusion_comp_inclusion]

variable {S : Supermanifold.{u}}

theorem LineFamily.IsIsometry.restrictTo {Y Z : LineFamily S} {φ : LocalHom Y.total Z.total}
    (hφ : IsIsometry (.id S) Y Z φ) {U : Opens Y.total.space} (h : U ≤ φ.domain) :
    IsIsometry (.id S) Y Z (φ.restrict h) := by
  have e : (Y.total.incl φ.domain).comp (Y.total.inclusion h) = Y.total.incl U :=
    incl_comp_inclusion h
  refine ⟨(congrArg (Hom.comp · (Y.total.inclusion h)) hφ.1).trans (congrArg Y.proj.comp e),
    fun c' hc' c hc y hy hy' => ?_⟩
  have k := (hφ.2 c' hc' c hc (Y.total.inclusion h y) hy hy').pullback
  exact (congrArg (fun i => LineChart.IsometricAt (Y.proj.comp i) (c'.pullback i)
    (c.pullback (φ.restrict h).map) y) e).mp k

namespace LineBordism

variable {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) {U₀ : Opens Y₀.total.space}
  {U₁ : Opens Y₁.total.space} (h₀ : U₀ ≤ B.source.domain) (h₁ : U₁ ≤ B.target.domain)
  (c₀ : range Y₀.incl ⊆ U₀) (c₁ : range Y₁.incl ⊆ U₁)
  (p₀ : B.source.image Y₀.plus ⊆ B.source.image (U₀ ∩ Y₀.plus))
  (p₁ : B.target.image Y₁.minus ⊆ B.target.image (U₁ ∩ Y₁.minus))

include p₀ p₁ in
theorem remainder_restrict :
    remainder (B.source.restrict h₀) (B.target.restrict h₁) = B.core := by
  rw [remainder, LocalHom.image_restrict, LocalHom.image_restrict,
    subset_antisymm (B.source.image_mono inter_subset_right) p₀,
    subset_antisymm (B.target.image_mono inter_subset_right) p₁]
  rfl

/-- The bordism `B` with the smaller neighbourhoods `U₀` and `U₁` of its ends. Their outer sides
have the same images in `B` as those of the old ones, so that the core remains the same. -/
def restrictEnds : LineBordism Y₀ Y₁ where
  family := B.family
  source := B.source.restrict h₀
  target := B.target.restrict h₁
  isIsometry_source := B.isIsometry_source.restrictTo h₀
  isIsometry_target := B.isIsometry_target.restrictTo h₁
  core_subset_source := c₀
  core_subset_target := c₁
  injOn_source := fun x hx y hy e => Subtype.ext (congrArg (fun z : B.source.domain => z.1)
    (B.injOn_source (x₁ := ⟨x.1, h₀ x.2⟩) hx (x₂ := ⟨y.1, h₀ y.2⟩) hy e))
  injOn_target := fun x hx y hy e => Subtype.ext (congrArg (fun z : B.target.domain => z.1)
    (B.injOn_target (x₁ := ⟨x.1, h₁ x.2⟩) hx (x₂ := ⟨y.1, h₁ y.2⟩) hy e))
  disjoint_source := by
    rw [LocalHom.image_restrict, LocalHom.image_restrict]
    exact B.disjoint_source.mono (B.source.image_mono inter_subset_right)
      (B.target.image_mono inter_subset_right)
  disjoint_target := by
    rw [LocalHom.image_restrict, LocalHom.image_restrict]
    exact B.disjoint_target.mono (B.target.image_mono inter_subset_right)
      (B.target.image_mono inter_subset_right)
  isProperMap_core := by
    rw [B.remainder_restrict h₀ h₁ p₀ p₁]
    exact B.isProperMap_core
  isThickening V₀ V₁ hV₀ hV₁ := by
    rw [B.remainder_restrict h₀ h₁ p₀ p₁, LocalHom.image_restrict, LocalHom.image_restrict]
    have h := B.isThickening (U₀ ⊓ V₀) (U₁ ⊓ V₁) (subset_inter c₀ hV₀) (subset_inter c₁ hV₁)
    rwa [Opens.coe_inf, Opens.coe_inf, inter_assoc, inter_assoc] at h

/-- The isomorphism from the bordism with smaller neighbourhoods of its ends. -/
def restrictEndsIncl : Map (.id S) (B.restrictEnds h₀ h₁ c₀ c₁ p₀ p₁) B :=
  have h := (B.remainder_restrict h₀ h₁ p₀ p₁).subset
  { onFamily := .ofSubset h
    isIsometric := ⟨_, rfl, B.family.isIsometry_id⟩
    onSource := .id Y₀
    onTarget := .id Y₁
    incoming_comp := (Germ.comp_id _).trans ((Germ.ofSubset_comp_mk h _).trans
      (Quot.sound (B.source.restrict_agreeNear h₀ c₀))).symm
    outgoing_comp := (Germ.comp_id _).trans ((Germ.ofSubset_comp_mk h _).trans
      (Quot.sound (B.target.restrict_agreeNear h₁ c₁))).symm }

theorem isFibrewise_restrictEndsIncl : (B.restrictEndsIncl h₀ h₁ c₀ c₁ p₀ p₁).IsFibrewise :=
  have h := B.remainder_restrict h₀ h₁ p₀ p₁
  ⟨Germ.isFibrewise_id _ _, Germ.isFibrewise_id _ _,
    Germ.isFibrewise_ofSubset _ h.subset h.superset⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

/-- The isomorphism from the bordism with smaller ends respects the maps to `X`. -/
theorem isOver_restrictEndsIncl (v : MapToManifold I X B.family.total) :
    (B.restrictEndsIncl h₀ h₁ c₀ c₁ p₀ p₁).onFamily.IsOver v v :=
  ⟨_, rfl, rfl⟩

/-- A morphism that respects maps to `X` on an open set still does so as a morphism to an open
subset, on smaller open sets. -/
theorem comp_restrict_toSub {φ : LocalHom M N} {u : MapToManifold I X M} {v : MapToManifold I X N}
    {U V : Opens M.space} {W : Opens N.space} (k : V ≤ φ.domain)
    (e : v.comp (φ.map.comp (M.inclusion k)) = u.comp (M.incl V)) (hUV : U ≤ V)
    (hU : U ≤ ((LocalHom.toSub W).comp φ).domain) :
    (v.comp (N.incl W)).comp (((LocalHom.toSub W).comp φ).restrict hU).map = u.comp (M.incl U) :=
  calc _ = v.comp (φ.map.comp (M.inclusion (hUV.trans k))) := by
        rw [MapToManifold.comp_comp, LocalHom.incl_comp_toSub_comp_restrict hU (hUV.trans k)]
        rfl
    _ = (v.comp (φ.map.comp (M.inclusion k))).comp (M.inclusion hUV) := by
        rw [MapToManifold.comp_comp, Hom.comp_assoc, inclusion_comp_inclusion]
    _ = _ := by rw [e, MapToManifold.comp_comp, incl_comp_inclusion]

/-- The inclusion of a neighbourhood of the core respects the maps to `X`. -/
theorem isOver_subIncl (B : LineBordism Y₀ Y₁) {W : Opens B.family.total.space} (hW : B.core ⊆ W)
    (v : MapToManifold I X B.family.total) :
    (B.subIncl hW).onFamily.IsOver (v.comp (B.family.total.incl W)) v :=
  ⟨_, rfl, (v.comp_comp (B.family.total.incl W) _).symm⟩

/-- **Bordisms over a manifold `X`.** Every bordism over `X` is isomorphic over `X`, by the identity
of its two objects, to one in which the maps of neighbourhoods of the objects to the bordism respect
the maps to `X` wherever they are defined. -/
theorem Over.exists_compatible {A₀ A₁ : LineObject.Over I X S} (B : Over A₀ A₁) :
    ∃ (B' : Over A₀ A₁) (φ : Over.Map (.id S) B' B), φ.onSource = .id _ ∧ φ.onTarget = .id _ ∧
      B'.toTarget.comp B'.source.map = A₀.2.comp (A₀.1.total.incl B'.source.domain) ∧
      B'.toTarget.comp B'.target.map = A₁.2.comp (A₁.1.total.incl B'.target.domain) := by
  obtain ⟨V₀, k₀, hV₀, e₀⟩ := Germ.isOver_mk_iff.1 B.isOver_incoming
  obtain ⟨V₁, k₁, hV₁, e₁⟩ := Germ.isOver_mk_iff.1 B.isOver_outgoing
  let W : Opens B.family.total.space := ⟨interior (B.core ∪ B.source.image (V₀ ∩ A₀.1.plus) ∪
    B.target.image (V₁ ∩ A₁.1.minus)), isOpen_interior⟩
  have hW : B.core ⊆ W := B.isThickening V₀ V₁ hV₀ hV₁
  let C := B.toLineBordism.sub hW
  have p₀ : C.source.image A₀.1.plus ⊆ C.source.image (↑(V₀ ⊓ C.source.domain) ∩ A₀.1.plus) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h, h'⟩ := LocalHom.mem_domain_comp.1 x.2
    rcases interior_subset h' with (h'' | ⟨z, hz, e⟩) | h''
    · exact (h'' (Or.inl ⟨_, hx, rfl⟩)).elim
    · obtain rfl : z = ⟨x.1, h⟩ := B.injOn_source hz.2 hx e
      exact ⟨x, ⟨⟨hz.1, x.2⟩, hx⟩, rfl⟩
    · exact (disjoint_left.1 B.disjoint_source ⟨_, hx, rfl⟩
        (B.target.image_mono (fun _ h => Or.inl h.2) h'')).elim
  have p₁ : C.target.image A₁.1.minus ⊆ C.target.image (↑(V₁ ⊓ C.target.domain) ∩ A₁.1.minus) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h, h'⟩ := LocalHom.mem_domain_comp.1 x.2
    rcases interior_subset h' with (h'' | h'') | ⟨z, hz, e⟩
    · exact (h'' (Or.inr ⟨_, hx, rfl⟩)).elim
    · exact (disjoint_left.1 B.disjoint_source (B.source.image_mono inter_subset_right h'')
        ⟨⟨x.1, h⟩, Or.inl hx, rfl⟩).elim
    · have hz' : z.1 ∈ C.target.domain := LocalHom.mem_domain_comp.2 ⟨z.2, e.symm ▸ h'⟩
      exact ⟨⟨z.1, hz'⟩, ⟨⟨hz.1, hz'⟩, hz.2⟩, Subtype.ext e⟩
  have g₀ := comp_restrict_toSub k₀ e₀ (W := W) (U := V₀ ⊓ C.source.domain) inf_le_left inf_le_right
  have g₁ := comp_restrict_toSub k₁ e₁ (W := W) (U := V₁ ⊓ C.target.domain) inf_le_left inf_le_right
  have c₀ := subset_inter hV₀ C.core_subset_source
  have c₁ := subset_inter hV₁ C.core_subset_target
  exact ⟨⟨C.restrictEnds inf_le_right inf_le_right c₀ c₁ p₀ p₁,
      B.toTarget.comp (B.family.total.incl W), ⟨_, rfl, g₀⟩, ⟨_, rfl, g₁⟩⟩,
    ⟨(B.toLineBordism.subIncl hW).comp (C.restrictEndsIncl inf_le_right inf_le_right c₀ c₁ p₀ p₁),
      Map.isFibrewise_comp (B.toLineBordism.isFibrewise_subIncl hW)
        (C.isFibrewise_restrictEndsIncl inf_le_right inf_le_right c₀ c₁ p₀ p₁),
      (isOver_subIncl B.toLineBordism hW B.toTarget).comp
        (isOver_restrictEndsIncl C inf_le_right inf_le_right c₀ c₁ p₀ p₁ _)⟩,
    LineObject.Map.ext (Germ.id_comp (.id _)), LineObject.Map.ext (Germ.id_comp (.id _)), g₀, g₁⟩

end LineBordism

end Supermanifold

end
