import Canon.Lemmas.FurtherNotions.TransverseEnds.Classes
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.RelativeClosed

/-!
# The relative skein module: universal property, and the case without framed points

The relative skein module is given by generators and relations.  With no framed points and the whole
manifold as region, the relative framed links are the framed links, with the same isotopies, skein
triples and unions with a trivial framed knot, and the relative skein module is the skein module of
the manifold.

## Main results

* `Skein.isRelLink_univ_iff`, `Skein.relBandIsotopic_univ_iff`: the links and their isotopies.
* `Skein.isRelSkeinTriple_univ_iff`, `Skein.isRelTrivialUnion_univ_iff`: the relations.
* `Skein.RelSkeinModule.existsUnique_linearEquiv_univ`: the modules.
* `Skein.RelSkeinModule.existsUnique_linearMap`: the universal property, for all framed points.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {ξ : Fin 0 → ℝ → W}

/-- Without framed points the bands of a relative framed link are closed. -/
theorem IsRelBandSystem.isEmpty_of_fin_zero {N : Set W} {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelBandSystem I N ξ b a) : IsEmpty (Fin m) :=
  ⟨fun j => ((isRelBandSystem_fin_zero_iff.1 h).2.2.2.2.2.2.2.1 j).choose.elim0⟩

/-- Without framed points the link of a system of bands is the union of its closed bands. -/
theorem IsRelBandSystem.bandSet_union_arcSet {N : Set W} {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelBandSystem I N ξ b a) (b' : Fin n → ℝ × ℝ → W)
    (a' : Fin m → ℝ × ℝ → W) : bandSet b' ∪ arcSet a' = bandSet b' := by
  have := h.isEmpty_of_fin_zero
  refine union_eq_self_of_subset_right ?_
  rintro _ ⟨j, -⟩
  exact isEmptyElim j

/-- With no framed points and the whole manifold as region, the relative framed links are the framed
links. -/
theorem isRelLink_univ_iff {L : Set W} :
    IsRelLink I univ ξ L ↔ ∃ K : FramedLink I W, (K : Set W) = L := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, m, b, a, h, rfl⟩
    exact ⟨⟨_, n, b, (isRelBandSystem_fin_zero_iff.1 h).1, h.bandSet_union_arcSet b a⟩, rfl⟩
  · rintro ⟨K, rfl⟩
    exact (K.isDirectedRelLink_univ ξ).1

/-- With no framed points and the whole manifold as region, the isotopies of bands of relative
framed links are those of framed links. -/
theorem relBandIsotopic_univ_iff {L L' : FramedLink I W} :
    RelBandIsotopic I univ ξ (L : Set W) (L' : Set W) ↔ L.BandIsotopic L' := by
  constructor
  · rintro ⟨n, m, b, a, hb, -, h, h₀, h₁⟩
    have h' := h 0 (left_mem_Icc.2 zero_le_one)
    exact ⟨n, b, hb, fun u hu => (isRelBandSystem_fin_zero_iff.1 (h u hu)).1,
      h₀.trans (h'.bandSet_union_arcSet _ _), h₁.trans (h'.bandSet_union_arcSet _ _)⟩
  · rintro ⟨n, b, hb, h, h₀, h₁⟩
    refine ⟨n, 0, b, fun _ j => j.elim0, hb, fun j => j.elim0,
      fun u hu => (h u hu).isRelBandSystem_univ ξ, ?_, ?_⟩ <;>
    rwa [arcSet_elim0, union_empty]

/-- With no framed points and the whole manifold as region, the unions with a trivial framed knot
are those of framed links. -/
theorem isRelTrivialUnion_univ_iff {o : Manifold.Orientation I W} {L L' : FramedLink I W} :
    IsRelTrivialUnion o univ ξ (L : Set W) (L' : Set W) ↔ IsTrivialUnion o L L' :=
  ⟨fun ⟨_, _, φ, hφ, _, h⟩ => ⟨φ, hφ, h⟩, fun h => h.isRelTrivialUnion_univ ξ⟩

/-- With no framed points and the whole manifold as region, the skein triples are those of framed
links. -/
theorem isRelSkeinTriple_univ_iff {o : Manifold.Orientation I W} {Lp L0 Li : FramedLink I W} :
    IsRelSkeinTriple o univ ξ (Lp : Set W) (L0 : Set W) (Li : Set W) ↔
      IsSkeinTriple o Lp L0 Li := by
  refine ⟨?_, fun h => h.isRelSkeinTriple_univ ξ⟩
  rintro ⟨-, -, φ, hφ, -, ⟨n, m, b, a, hb, hL, hover, hunder⟩, h⟩
  have := hb.isEmpty_of_fin_zero
  have key {S} (hS : IsCrossStrip b φ S ∨ IsArcCrossStrip a φ S) : IsCrossStrip b φ S :=
    hS.resolve_right fun ⟨j, _⟩ => isEmptyElim j
  exact ⟨φ, hφ, ⟨n, b, (isRelBandSystem_fin_zero_iff.1 hb).1,
    hL.trans (hb.bandSet_union_arcSet b a), key hover, key hunder⟩, h⟩

/-- With no framed points and the whole manifold as region, the relative skein module is the skein
module, with the same classes of links. -/
theorem RelSkeinModule.existsUnique_linearEquiv_univ (o : Manifold.Orientation I W)
    (ξ : Fin 0 → ℝ → W) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃! e : RelSkeinModule o univ ξ R A ≃ₗ[R] SkeinModule o R A,
      ∀ L : FramedLink I W, e (RelSkeinModule.mk o univ ξ R A L) = SkeinModule.mk o R A L := by
  classical
  let F (L : Set W) : SkeinModule o R A :=
    if h : ∃ K : FramedLink I W, (K : Set W) = L then SkeinModule.mk o R A h.choose else 0
  have hF (K : FramedLink I W) : F K = SkeinModule.mk o R A K := by
    have h : ∃ K' : FramedLink I W, (K' : Set W) = K := ⟨K, rfl⟩
    exact (dif_pos h).trans (congrArg _ (FramedLink.ext h.choose_spec))
  let f : RelSkeinModule o univ ξ R A →ₗ[R] SkeinModule o R A := RelSkeinModule.lift F
    (fun L L' h => by
      obtain ⟨K, rfl⟩ := isRelLink_univ_iff.1 h.isRelLink_fst
      obtain ⟨K', rfl⟩ := isRelLink_univ_iff.1 h.isRelLink_snd
      rw [hF, hF]
      exact SkeinModule.mk_eq_of_isotopic o R A (relBandIsotopic_univ_iff.1 h).isotopic)
    (fun Lp L0 Li h => by
      obtain ⟨Kp, rfl⟩ := isRelLink_univ_iff.1 h.isRelLink_pos
      obtain ⟨K0, rfl⟩ := isRelLink_univ_iff.1 h.1
      obtain ⟨Ki, rfl⟩ := isRelLink_univ_iff.1 h.2.1
      rw [hF, hF, hF]
      exact SkeinModule.mk_skeinTriple o R A (isRelSkeinTriple_univ_iff.1 h))
    (fun L L' h => by
      obtain ⟨K, rfl⟩ := isRelLink_univ_iff.1 h.1
      obtain ⟨K', rfl⟩ := isRelLink_univ_iff.1 h.2.1
      rw [hF, hF]
      exact SkeinModule.mk_trivialUnion o R A (isRelTrivialUnion_univ_iff.1 h))
  have hf (K : FramedLink I W) : f (RelSkeinModule.mk o univ ξ R A K) = SkeinModule.mk o R A K :=
    (RelSkeinModule.lift_mk _ _ _ _ (K.isDirectedRelLink_univ ξ).1).trans (hF K)
  let g : SkeinModule o R A →ₗ[R] RelSkeinModule o univ ξ R A :=
    SkeinModule.lift o R A (fun K => RelSkeinModule.mk o univ ξ R A K)
      (fun _ _ => FramedLink.IsotopicB.map_eq fun K K' h =>
        RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ R A (relBandIsotopic_univ_iff.2 h))
      (fun _ _ _ h => RelSkeinModule.mk_eq_of_isRelSkeinTriple o univ ξ R A
        (isRelSkeinTriple_univ_iff.2 h))
      (fun _ _ h => RelSkeinModule.mk_eq_of_isRelTrivialUnion o univ ξ R A
        (isRelTrivialUnion_univ_iff.2 h))
  have hg (K : FramedLink I W) : g (SkeinModule.mk o R A K) = RelSkeinModule.mk o univ ξ R A K :=
    SkeinModule.lift_mk o R A _ _ _ _ K
  refine ⟨LinearEquiv.ofLinearMap f g (SkeinModule.hom_ext o R A fun K => ?_)
    (RelSkeinModule.hom_ext fun L hL => ?_), hf, fun e he => ?_⟩
  · exact (congrArg f (hg K)).trans (hf K)
  · obtain ⟨K, rfl⟩ := isRelLink_univ_iff.1 hL
    exact (congrArg g (hf K)).trans (hg K)
  · refine LinearEquiv.toLinearMap_injective (RelSkeinModule.hom_ext fun L hL => ?_)
    obtain ⟨K, rfl⟩ := isRelLink_univ_iff.1 hL
    exact (he K).trans (hf K).symm

variable {o : Manifold.Orientation I W} {N : Set W} {k : ℕ} {η : Fin k → ℝ → W} {R : Type*}
  [CommRing R] {A : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]

/-- A function `Φ` of relative framed links with values in a module comes from exactly one linear
map on the relative skein module, if it is constant along isotopies and satisfies the relations
`Φ L₊ = A Φ L₀ + A⁻¹ Φ L∞` and `Φ (L ⊔ O) = -(A² + A⁻²) Φ L`. -/
theorem RelSkeinModule.existsUnique_linearMap (Φ : Set W → M)
    (hiso : ∀ L L', RelBandIsotopic I N η L L' → Φ L = Φ L')
    (htriple : ∀ Lp L0 Li, IsRelSkeinTriple o N η Lp L0 Li →
      Φ Lp = (A : R) • Φ L0 + ((A⁻¹ : Rˣ) : R) • Φ Li)
    (hunion : ∀ L L', IsRelTrivialUnion o N η L L' →
      Φ L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Φ L)) :
    ∃! f : RelSkeinModule o N η R A →ₗ[R] M,
      ∀ L, IsRelLink I N η L → f (RelSkeinModule.mk o N η R A L) = Φ L :=
  ⟨lift Φ hiso htriple hunion, fun _ hL => lift_mk _ _ _ _ hL, fun _ hg =>
    hom_ext fun L hL => (hg L hL).trans (lift_mk _ hiso htriple hunion hL).symm⟩

end Skein
