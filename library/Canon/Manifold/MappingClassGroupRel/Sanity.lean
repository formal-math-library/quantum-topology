/-
Tests for the mapping class group relative to a framed sphere and its forgetful map: the
framed sphere filling the manifold, the empty sphere, a framed 0-sphere in the line, the closed
annulus relative to its boundary, and the relation with the oriented mapping class group.
-/
import Canon.Manifold.MappingClassGroupRel
import Canon.Lemmas.Manifold.LineFamily
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.Surface.AnnulusBoundaryCircles

/-!
# Tests for `Manifold.MCGRel`

* The members of `Manifold.diffeoGroupRel I s` are the diffeomorphisms `d` with `d (s x) = s x`
  for all `x` (`mem_diffeoGroupRel_iff`): the diffeomorphisms of the manifold that fix the image
  of `s` pointwise (`diffeoGroupRel_eq_inf_fixing`).  Classes multiply by composing
  representatives (`mul_eq_mk_mul`).
* A framed sphere that fills the manifold, such as `Sⁿ × D⁰ → Sⁿ`: only the identity fixes it,
  so the relative mapping class group is trivial (`diffeoGroupRel_eq_bot_of_surjective`,
  `subsingleton_mcgRel_of_surjective`, `subsingleton_mcgRel_circle`).
* The line.  The reflection `x ↦ -x` is a diffeomorphism of the line (`neg_mem_diffeoGroup`);
  it does not fix a map with a value other than the origin (`neg_notMem_diffeoGroupRel`), for
  instance a framed 0-sphere, a pair of disjoint intervals, which it maps onto itself while
  exchanging the two intervals (`neg_notMem_diffeoGroupRel_zeroSphere`).
* The closed annulus `Circle × [0, 1]` relative to its two boundary circles, parametrised by
  `S¹ × S⁰` (`Surface.AnnulusTwist.boundaryCircles`).  A twist is a member exactly when it turns
  the top circle a whole number of times (`twist_mem_diffeoGroupRel_circles_iff`); twists by
  different whole numbers have different classes (`mk_twist_eq_mk_twist_iff`), so the class of
  the Dehn twist has infinite order (`not_isOfFinOrder_mk_twist`).
* Orientations.  On a connected oriented manifold a diffeomorphism that fixes a map whose image
  has an interior point, such as a framed sphere, preserves the orientation
  (`diffeoGroupRel_le_orientationPreserving`).
* Link with `Surface.Mod`.  The group `Surface.diffeoGroup o ∅` consists of the
  orientation-preserving members of the group relative to the inclusion of the boundary
  (`diffeoGroup_eq_inf_diffeoGroupRel`), and sending a class to its class is a homomorphism
  from `Surface.Mod o ∅` to the mapping class group relative to the boundary
  (`exists_monoidHom_mod_mcgRel`).
-/

namespace Manifold.MappingClassGroupRelSanity

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : Type*} (s : X → M)

/-- The members of `Diff(M, s)` are the homeomorphisms `d` that are smooth with smooth inverse
and satisfy `d (s x) = s x` for every `x`, that is `d ∘ s = s`. -/
theorem mem_diffeoGroupRel_iff (d : M ≃ₜ M) :
    d ∈ diffeoGroupRel I s ↔
      ContMDiff I I ∞ d ∧ ContMDiff I I ∞ d.symm ∧ ∀ x, d (s x) = s x :=
  ⟨fun h => ⟨h.1, h.2.1, fun x => congrFun h.2.2 x⟩,
    fun h => ⟨h.1, h.2.1, funext h.2.2⟩⟩

/-- `Diff(M, s)` consists of the diffeomorphisms of `M`, the members of the group for the map
with empty domain, that fix every point of the image of `s`. -/
theorem diffeoGroupRel_eq_inf_fixing :
    diffeoGroupRel I s =
      diffeoGroupRel I (fun x : PEmpty.{1} => (x.elim : M)) ⊓ Homeomorph.fixing (Set.range s) := by
  ext d
  constructor
  · intro h
    refine ⟨diffeoGroupRel_le_empty I s h, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact congrFun h.2.2 x
  · rintro ⟨h1, h2⟩
    exact ⟨h1.1, h1.2.1, funext fun x => h2 (s x) ⟨x, rfl⟩⟩

/-- Classes multiply by composing representatives. -/
theorem mul_eq_mk_mul (f g : diffeoGroupRel I s) (x : M) :
    (QuotientGroup.mk f : MCGRel I s) * QuotientGroup.mk g = QuotientGroup.mk (f * g) ∧
      ((f * g : diffeoGroupRel I s) : M ≃ₜ M) x = (f : M ≃ₜ M) ((g : M ≃ₜ M) x) :=
  ⟨rfl, rfl⟩

/-- A map `s` onto the manifold, such as a framed sphere `Sⁿ × D⁰ → Sⁿ` filling it, is fixed
by the identity only. -/
theorem diffeoGroupRel_eq_bot_of_surjective (hs : Function.Surjective s) :
    diffeoGroupRel I s = ⊥ := by
  rw [eq_bot_iff]
  intro d hd
  rw [Subgroup.mem_bot]
  ext y
  obtain ⟨x, rfl⟩ := hs y
  exact congrFun hd.2.2 x

/-- The mapping class group relative to a map onto the manifold is trivial. -/
theorem subsingleton_mcgRel_of_surjective (hs : Function.Surjective s) :
    Subsingleton (MCGRel I s) := by
  have h : ∀ f : diffeoGroupRel I s, f = 1 := by
    intro f
    have hf : (f : M ≃ₜ M) ∈ (⊥ : Subgroup (M ≃ₜ M)) := by
      rw [← diffeoGroupRel_eq_bot_of_surjective I s hs]
      exact f.2
    exact Subtype.ext (Subgroup.mem_bot.1 hf)
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
  rw [h f, h g]

end General

section Circle

/-- A framed 1-sphere in the circle: the identification `S¹ × D⁰ → S¹`, the disc `D⁰` being a
point.  The mapping class group of the circle relative to it is trivial. -/
theorem subsingleton_mcgRel_circle :
    Subsingleton (MCGRel (𝓡 1) (fun p : Circle × Unit => p.1)) :=
  subsingleton_mcgRel_of_surjective (𝓡 1) _ fun z => ⟨(z, ()), rfl⟩

end Circle

section Line

variable {X : Type*} (s : X → ℝ)

/-- The reflection `x ↦ -x` is a diffeomorphism of the line. -/
theorem neg_mem_diffeoGroup :
    Homeomorph.neg ℝ ∈ diffeoGroupRel 𝓘(ℝ, ℝ) (fun x : PEmpty.{1} => (x.elim : ℝ)) :=
  ⟨contDiff_neg.contMDiff, contDiff_neg.contMDiff, funext fun x => x.elim⟩

/-- The reflection of the line does not fix a map that takes a value other than the origin: it
is a diffeomorphism of the line outside `Diff(ℝ, s)`. -/
theorem neg_notMem_diffeoGroupRel (x : X) (hx : s x ≠ 0) :
    Homeomorph.neg ℝ ∉ diffeoGroupRel 𝓘(ℝ, ℝ) s := by
  intro h
  have h1 : -(s x) = s x := congrFun h.2.2 x
  exact hx (by linarith)

/-- A framed 0-sphere in the line: the two intervals `[2, 4]` and `[-4, -2]`, parametrised by
`S⁰ × D¹` with `S⁰` the two truth values and `D¹ = [-1, 1]`.  The reflection of the line maps
the pair of intervals onto itself but exchanges the two intervals, so it does not fix the
framed sphere: it is not a member of the relative group. -/
theorem neg_notMem_diffeoGroupRel_zeroSphere :
    Homeomorph.neg ℝ ∉ diffeoGroupRel 𝓘(ℝ, ℝ)
      (fun p : Bool × Set.Icc (-1 : ℝ) 1 => cond p.1 (3 - (p.2 : ℝ)) (-3 + (p.2 : ℝ))) := by
  refine neg_notMem_diffeoGroupRel _ (true, ⟨0, by norm_num⟩) ?_
  norm_num

end Line

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (o : Manifold.Orientation I M) {X : Type*} (s : X → M)

/-- Orientations do not matter for a framed sphere in a connected manifold.  If the manifold is
connected and the image of `s` has an interior point, as the image of an embedding of
`Sᵏ × Dⁿ⁻ᵏ` has, then every diffeomorphism `d` with `d ∘ s = s` preserves each orientation of
the manifold: it is the identity near that point. -/
theorem diffeoGroupRel_le_orientationPreserving [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (hs : (interior (Set.range s)).Nonempty) :
    diffeoGroupRel I s ≤ Surface.orientationPreserving o := by
  intro d hd
  obtain ⟨x₀, hx₀⟩ := hs
  let Φ : M ≃ₘ^∞⟮I, I⟯ M :=
    { toEquiv := d.toEquiv
      contMDiff_toFun := hd.1
      contMDiff_invFun := hd.2.1 }
  have hfix : ∀ x, x ∉ (interior (Set.range s))ᶜ → Φ x = x := by
    intro x hx
    obtain ⟨y, rfl⟩ := interior_subset (Set.notMem_compl_iff.1 hx)
    exact congrFun hd.2.2 y
  have h := Manifold.Orientation.preserves_diffeomorph_of_eq_off (n := ∞) (by simp) o Φ
    (D := Set.univ) isPreconnected_univ isOpen_interior.isClosed_compl (Set.subset_univ _) hfix
    (Set.mem_univ x₀) (Set.notMem_compl_iff.2 hx₀)
  exact ⟨hd.1, hd.2.1, h⟩

/-- Link with `Surface.Mod`: the group `Surface.diffeoGroup o ∅` of the orientation-preserving
diffeomorphisms that fix the boundary pointwise consists of the orientation-preserving members
of `Diff(M, s)` for the inclusion `s` of the boundary. -/
theorem diffeoGroup_eq_inf_diffeoGroupRel :
    Surface.diffeoGroup o ∅ =
      Surface.orientationPreserving o ⊓ diffeoGroupRel I (Subtype.val : I.boundary M → M) := by
  ext d
  constructor
  · intro h
    exact ⟨h.1.1, h.1.1.1, h.1.1.2.1, funext fun x => h.1.2 x x.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun x hx => congrFun h2.2.2 ⟨x, hx⟩⟩, Set.image_empty _⟩

/-- Link with `Surface.Mod`: sending the class of an orientation-preserving diffeomorphism that
fixes the boundary to its class relative to the inclusion of the boundary is a homomorphism
from the oriented mapping class group to the relative mapping class group. -/
theorem exists_monoidHom_mod_mcgRel :
    ∃ φ : Surface.Mod o ∅ →* MCGRel I (Subtype.val : I.boundary M → M),
      ∀ (f : Surface.diffeoGroup o ∅) (hf : (f : M ≃ₜ M) ∈ diffeoGroupRel I
        (Subtype.val : I.boundary M → M)), φ (QuotientGroup.mk f) = QuotientGroup.mk ⟨f, hf⟩ := by
  have hle : Surface.diffeoGroup o ∅ ≤ diffeoGroupRel I (Subtype.val : I.boundary M → M) := by
    rw [diffeoGroup_eq_inf_diffeoGroupRel]
    exact inf_le_right
  refine ⟨QuotientGroup.map (Surface.smoothIsotopicToOne o ∅)
    (isotopicToOneRel I (Subtype.val : I.boundary M → M))
    (Subgroup.inclusion hle) fun f hf => ?_, fun f hf => rfl⟩
  obtain ⟨F, hF, hs, h0, h1⟩ := hf
  exact ⟨F, fun t => hle (hF t), hs, h0, h1⟩

end Orientation

section Annulus

open Surface.AnnulusTwist

/-- On the closed annulus relative to its two boundary circles, the twist
`(z, t) ↦ (z * exp (2π i c ρ(t)), t)` by `c` turns, where the profile `ρ` is `0` near the
bottom circle and `1` near the top circle, is a member of the group exactly when `c` is a
whole number: the twist by half a turn is a diffeomorphism of the annulus that moves the top
circle. -/
theorem twist_mem_diffeoGroupRel_circles_iff (c : ℝ) :
    twist c ∈ diffeoGroupRel ((𝓡 1).prod (𝓡∂ 1)) boundaryCircles ↔ ∃ n : ℤ, c = n := by
  constructor
  · intro h
    exact exists_int_of_twist_comp_boundaryCircles h.2.2
  · rintro ⟨n, rfl⟩
    exact ⟨contMDiff_twist _, contMDiff_twist_symm _, twist_intCast_boundaryCircles n⟩

/-- The twists of the annulus by different whole numbers of turns have different classes
relative to the boundary circles: an isotopy between them would fix both circles pointwise,
and the angle swept along an arc joining the two circles cannot change during such an
isotopy. -/
theorem mk_twist_eq_mk_twist_iff (m n : ℤ)
    (a b : diffeoGroupRel ((𝓡 1).prod (𝓡∂ 1)) boundaryCircles)
    (ha : (a : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist m)
    (hb : (b : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist n) :
    (QuotientGroup.mk a : MCGRel ((𝓡 1).prod (𝓡∂ 1)) boundaryCircles) = QuotientGroup.mk b ↔
      m = n := by
  constructor
  · intro h
    rw [QuotientGroup.eq, mem_isotopicToOneRel] at h
    obtain ⟨F, hF, hs, h0, h1⟩ := h
    have e : ((a⁻¹ * b : diffeoGroupRel ((𝓡 1).prod (𝓡∂ 1)) boundaryCircles) :
        Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist ((n - m : ℤ) : ℝ) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ha, hb, twist_inv, ← twist_add]
      congr 1
      push_cast
      ring
    have h2 : n - m = 0 := eq_zero_of_isotopy_twist hs.continuous
      (fun r _ hp => apply_eq_of_comp_boundaryCircles (hF r).2.2 hp) (h0.trans e) h1
    omega
  · rintro rfl
    rw [Subtype.ext (ha.trans hb.symm)]

/-- The class of the twist of the annulus by one turn, the Dehn twist about the core circle,
has infinite order in the mapping class group relative to the boundary circles. -/
theorem not_isOfFinOrder_mk_twist (a : diffeoGroupRel ((𝓡 1).prod (𝓡∂ 1)) boundaryCircles)
    (ha : (a : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist 1) :
    ¬ IsOfFinOrder (QuotientGroup.mk a : MCGRel ((𝓡 1).prod (𝓡∂ 1)) boundaryCircles) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, h⟩
  rw [← QuotientGroup.mk_pow] at h
  have e : ((a ^ k : diffeoGroupRel ((𝓡 1).prod (𝓡∂ 1)) boundaryCircles) :
      Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist ((k : ℤ) : ℝ) := by
    rw [SubgroupClass.coe_pow, ha, twist_one_pow, Int.cast_natCast]
  have e' : ((1 : diffeoGroupRel ((𝓡 1).prod (𝓡∂ 1)) boundaryCircles) :
      Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist ((0 : ℤ) : ℝ) := by
    rw [Int.cast_zero, twist_zero]
    rfl
  have h2 := (mk_twist_eq_mk_twist_iff (k : ℤ) 0 (a ^ k) 1 e e').1 h
  omega

end Annulus

end Manifold.MappingClassGroupRelSanity
