/-
Transport of the relative Kauffman bracket skein module along a diffeomorphism of the manifold.
-/
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Transport of the relative skein module along a diffeomorphism

An orientation-preserving diffeomorphism `Θ` of a manifold `W` carries the relative framed links
of `W` with the framed points `ξ` to the relative framed links with the framed points `Θ ∘ ξ`,
together with their isotopies of bands, skein triples and unions with a trivial framed knot.
It therefore induces a linear equivalence of the relative Kauffman bracket skein modules which
sends the class of `L` to the class of `Θ '' L`.

## Main results

* `Skein.IsRelLinkParam.image_diffeomorph`, `Skein.Directed.IsRelLink.image_diffeomorph`,
  `Skein.Directed.IsRelFramingOf.image_diffeomorph`,
  `Skein.Directed.RelBandIsotopic.image_diffeomorph`,
  `Skein.Directed.IsRelSkeinTriple.image_diffeomorph`,
  `Skein.Directed.IsRelTrivialUnion.image_diffeomorph`: the images of parametrisations, links,
  framings, isotopies of bands, skein triples and unions with a trivial framed knot.
* `Skein.Directed.RelSkeinModule.exists_linearMap_image_diffeomorph`: the induced linear map.
* `Skein.exists_linearEquiv_of_diffeomorph`: the induced linear equivalence.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k : ℕ} {ξ ξ' : Fin k → ℝ → W}

omit [T2Space W] [IsManifold I ∞ W] in
/-- A diffeomorphism of a manifold carries boundary points to boundary points and interior
points to interior points. -/
theorem mem_regionBoundary_univ_diffeomorph_iff (Θ : W ≃ₘ⟮I, I⟯ W) (x : W) :
    Θ x ∈ regionBoundary I (univ : Set W) ↔ x ∈ regionBoundary I (univ : Set W) := by
  rw [regionBoundary_univ_eq_boundary]
  have h := Θ.preimage_boundary (by simp)
  exact (Set.ext_iff.1 h x)

/-- **Transport of parametrisations.**  A diffeomorphism `Θ` of `W` carries a parametrisation
of a relative framed link of `W` with the framed points `ξ` to a parametrisation of a relative
framed link with the framed points `ξ'`, when `ξ' i t = Θ (ξ i t)` on `[-1, 1]`. -/
theorem IsRelLinkParam.image_diffeomorph (Θ : W ≃ₘ⟮I, I⟯ W)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ' i t) {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I univ ξ b a) :
    IsRelLinkParam I univ ξ' (fun i p => Θ (b i p)) (fun j p => Θ (a j p)) :=
  h.comp_left Θ.contMDiff Θ.injective.injOn
    (fun x _ => injective_mfderiv_of_leftInverse (Θ.contMDiff.mdifferentiableAt (by simp))
      (Θ.symm.contMDiff.mdifferentiableAt (by simp)) Θ.symm_apply_apply)
    (fun x _ hx => ⟨mem_univ _, fun hb => hx ((mem_regionBoundary_univ_diffeomorph_iff Θ x).1 hb)⟩)
    (fun x _ hx => ⟨mem_univ _, (mem_regionBoundary_univ_diffeomorph_iff Θ x).2 hx⟩)
    fun i t ht _ _ => hξ i t ht

/-- A diffeomorphism carries relative framed links to relative framed links. -/
theorem Directed.IsRelLink.image_diffeomorph (Θ : W ≃ₘ⟮I, I⟯ W)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ' i t) {L : Set W}
    (h : Directed.IsRelLink I univ ξ L) : Directed.IsRelLink I univ ξ' (Θ '' L) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  exact ⟨n, m, _, _, hp.image_diffeomorph Θ hξ, by rw [image_union, bandSet_comp, arcSet_map]⟩

/-- A diffeomorphism carries a framing of a system of curves to a framing of the image
system. -/
theorem Directed.IsRelFramingOf.image_diffeomorph (Θ : W ≃ₘ⟮I, I⟯ W)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ' i t) {L K : Set W}
    (h : Directed.IsRelFramingOf I univ ξ L K) :
    Directed.IsRelFramingOf I univ ξ' (Θ '' L) (Θ '' K) := by
  obtain ⟨-, n, m, b, a, hp, rfl, rfl⟩ := h
  refine ⟨⟨n, m, _, _, hp.image_diffeomorph Θ hξ, by rw [image_union, bandSet_comp, arcSet_map]⟩,
    n, m, _, _, hp.image_diffeomorph Θ hξ, by rw [image_union, bandSet_comp, arcSet_map], ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, s, rfl⟩
    · exact Or.inr ⟨j, s, hs0, hs1, rfl⟩
  · rintro (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, s, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨j, s, hs0, hs1, rfl⟩, rfl⟩

/-- A diffeomorphism carries isotopies of bands of relative framed links to isotopies of
bands. -/
theorem Directed.RelBandIsotopic.image_diffeomorph (Θ : W ≃ₘ⟮I, I⟯ W)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ' i t) {L L' : Set W}
    (h : Directed.RelBandIsotopic I univ ξ L L') :
    Directed.RelBandIsotopic I univ ξ' (Θ '' L) (Θ '' L') := by
  obtain ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩ := h
  exact ⟨n, m, fun u i p => Θ (b u i p), fun u j p => Θ (a u j p),
    fun i => Θ.contMDiff.comp (hb i), fun j => Θ.contMDiff.comp_contMDiffOn (ha j),
    fun u hu => (hp u hu).image_diffeomorph Θ hξ,
    by rw [image_union, bandSet_comp, arcSet_map], by rw [image_union, bandSet_comp, arcSet_map]⟩

variable {o : Manifold.Orientation I W}

/-- An orientation-preserving diffeomorphism carries skein triples of relative framed links to
skein triples. -/
theorem Directed.IsRelSkeinTriple.image_diffeomorph (Θ : W ≃ₘ⟮I, I⟯ W) (hΘ : o.Preserves o Θ)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ' i t) {Lp L0 Li : Set W}
    (h : Directed.IsRelSkeinTriple o univ ξ Lp L0 Li) :
    Directed.IsRelSkeinTriple o univ ξ' (Θ '' Lp) (Θ '' L0) (Θ '' Li) := by
  obtain ⟨h0, hi, φ, hφ, -, ⟨n, m, b, a, hp, hLp, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := h
  have hinj : Function.Injective (Θ : W → W) := Θ.injective
  refine ⟨h0.image_diffeomorph Θ hξ, hi.image_diffeomorph Θ hξ, Θ ∘ φ,
    hφ.comp Θ.contMDiff Θ.injective hΘ, by rw [interior_univ]; exact subset_univ _,
    ⟨n, m, _, _, hp.image_diffeomorph Θ hξ, by rw [hLp, image_union, bandSet_comp, arcSet_map],
      hover.imp (IsCrossStrip.map Θ) (IsArcCrossStrip.map Θ),
      hunder.imp (IsCrossStrip.map Θ) (IsArcCrossStrip.map Θ)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, image_comp, ← image_inter hinj, e1]
  · rw [image_comp, image_comp, ← image_inter hinj, e2]
  · rw [image_comp, image_comp, ← image_inter hinj, e3]
  · rw [image_comp, ← image_sdiff hinj, ← image_sdiff hinj, e4]
  · rw [image_comp, ← image_sdiff hinj, ← image_sdiff hinj, e5]

/-- An orientation-preserving diffeomorphism carries unions of relative framed links with a
trivial framed knot to such unions. -/
theorem Directed.IsRelTrivialUnion.image_diffeomorph (Θ : W ≃ₘ⟮I, I⟯ W) (hΘ : o.Preserves o Θ)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ' i t) {L L' : Set W}
    (h : Directed.IsRelTrivialUnion o univ ξ L L') :
    Directed.IsRelTrivialUnion o univ ξ' (Θ '' L) (Θ '' L') := by
  obtain ⟨hL, hL', φ, hφ, -, hd, e⟩ := h
  refine ⟨hL.image_diffeomorph Θ hξ, hL'.image_diffeomorph Θ hξ, Θ ∘ φ,
    hφ.comp Θ.contMDiff Θ.injective hΘ, by rw [interior_univ]; exact subset_univ _, ?_, ?_⟩
  · rw [image_comp]
    exact (disjoint_image_iff Θ.injective).2 hd
  · rw [e, image_union, image_comp]

/-- **The linear map induced by a diffeomorphism.**  An orientation-preserving diffeomorphism
`Θ` of `W` induces a linear map from the relative skein module of `W` with the framed points `ξ`
to the one with the framed points `ξ'`, when `ξ' i t = Θ (ξ i t)` on `[-1, 1]`; it sends the
class of a relative framed link `L` to the class of `Θ '' L`. -/
theorem Directed.RelSkeinModule.exists_linearMap_image_diffeomorph (o : Manifold.Orientation I W)
    (Θ : W ≃ₘ⟮I, I⟯ W) (hΘ : o.Preserves o Θ)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ' i t) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ f : Directed.RelSkeinModule o univ ξ R A →ₗ[R] Directed.RelSkeinModule o univ ξ' R A,
      ∀ L, Directed.IsRelLink I univ ξ L →
        f (Directed.RelSkeinModule.mk o univ ξ R A L) =
          Directed.RelSkeinModule.mk o univ ξ' R A (Θ '' L) :=
  ⟨Directed.RelSkeinModule.lift (fun L => Directed.RelSkeinModule.mk o univ ξ' R A (Θ '' L))
      (fun _ _ h => Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ' R A
        (h.image_diffeomorph Θ hξ))
      (fun _ _ _ h => Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple o univ ξ' R A
        (h.image_diffeomorph Θ hΘ hξ))
      (fun _ _ h => Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion o univ ξ' R A
        (h.image_diffeomorph Θ hΘ hξ)),
    fun _ hL => Directed.RelSkeinModule.lift_mk _ _ _ _ hL⟩

/-- **Transport of the relative skein module along a diffeomorphism.**  An orientation-preserving
diffeomorphism `Θ` of `W` induces a linear equivalence from the relative skein module of `W` with
the framed points `ξ` to the one with the framed points `Θ ∘ ξ`, which sends the class of every
subset `L` to the class of `Θ '' L`. -/
theorem exists_linearEquiv_of_diffeomorph (o : Manifold.Orientation I W) (ξ : Fin k → ℝ → W)
    (Θ : W ≃ₘ⟮I, I⟯ W) (hΘ : o.Preserves o Θ) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : Directed.RelSkeinModule o univ ξ R A ≃ₗ[R]
      Directed.RelSkeinModule o univ (fun i t => Θ (ξ i t)) R A,
      ∀ L, e (Directed.RelSkeinModule.mk o univ ξ R A L) =
        Directed.RelSkeinModule.mk o univ (fun i t => Θ (ξ i t)) R A (Θ '' L) := by
  have hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = (fun i t => Θ (ξ i t)) i t := fun _ _ _ => rfl
  have hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ.symm ((fun i t => Θ (ξ i t)) i t) = ξ i t :=
    fun i t _ => Θ.symm_apply_apply _
  obtain ⟨f, hf⟩ := Directed.RelSkeinModule.exists_linearMap_image_diffeomorph o Θ hΘ hξ R A
  obtain ⟨g, hg⟩ := Directed.RelSkeinModule.exists_linearMap_image_diffeomorph o Θ.symm
    hΘ.diffeomorph_symm hξ' R A
  have hsymm : ∀ L : Set W, Θ.symm '' (Θ '' L) = L := fun L => by
    rw [← image_comp]
    have : (Θ.symm ∘ Θ : W → W) = id := funext Θ.symm_apply_apply
    rw [this, image_id]
  have hsymm' : ∀ L : Set W, Θ '' (Θ.symm '' L) = L := fun L => by
    rw [← image_comp]
    have : (Θ ∘ Θ.symm : W → W) = id := funext Θ.apply_symm_apply
    rw [this, image_id]
  refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_, fun L => ?_⟩
  · refine Directed.RelSkeinModule.hom_ext fun L hL => ?_
    rw [LinearMap.comp_apply, hg L hL, hf _ (hL.image_diffeomorph Θ.symm hξ'), hsymm' L]
    rfl
  · refine Directed.RelSkeinModule.hom_ext fun L hL => ?_
    rw [LinearMap.comp_apply, hf L hL, hg _ (hL.image_diffeomorph Θ hξ), hsymm L]
    rfl
  · by_cases hL : Directed.IsRelLink I univ ξ L
    · exact hf L hL
    · have hL' : ¬ Directed.IsRelLink I univ (fun i t => Θ (ξ i t)) (Θ '' L) := fun h =>
        hL (hsymm L ▸ h.image_diffeomorph Θ.symm hξ')
      rw [Directed.RelSkeinModule.mk_eq_zero_of_not_isRelLink o univ ξ R A hL,
        Directed.RelSkeinModule.mk_eq_zero_of_not_isRelLink o univ _ R A hL', map_zero]

end Skein
