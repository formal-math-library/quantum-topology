/-
Triangulations, edge classes and localized algebras under isomorphisms of marked surfaces.
-/
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Skein.MullerTransport.BraceletClass
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealTriangulation.CongrDiffeomorph
import Canon.Skein.Muller.Cluster

/-!
# Triangulated marked surfaces under diffeomorphisms

An orientation-preserving diffeomorphism of marked surfaces carries an ideal triangulation of the
complement of the marked points to one with the same labels of the sides.  The triangulations of
the marked surfaces, the classes of their edges, the localized skein algebras and the seeds of
the two sides correspond under the induced homomorphism of the skein algebras.

## Main results

* `Skein.MullerSkein.exists_idealTriangulation_preimage`: the triangulation of the source.
* `Skein.MullerSkein.isTriangulation_iff_of_diffeomorph`,
  `Skein.MullerSkein.isEdgeClass_map_iff`, `Skein.MullerSkein.isLocalizedAlgebra_comp_map_iff`,
  `Skein.MullerSkein.isTriangulationSeed_comp_map_iff`: the correspondences.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Skein.MullerSkein

variable {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}
  {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {o : Manifold.Orientation (𝓡∂ 2) S}
  (Φ : S₀ ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) {V : TopologicalSpace.Opens S₀} {U : TopologicalSpace.Opens S}

/-- An orientation-preserving diffeomorphism carrying `V` onto `U` restricts to one between
them, for the restricted orientations, and so does its inverse. -/
theorem exists_diffeomorph_restrict (ho : o₀.Preserves o Φ) (himg : Φ '' V = U) :
    ∃ ψ : V ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U, (∀ x : V, (ψ x : S) = Φ x) ∧
      (o₀.restrictOpens V).Preserves (o.restrictOpens U) ψ ∧
      (o.restrictOpens U).Preserves (o₀.restrictOpens V) ψ.symm := by
  obtain ⟨ψ, hψ⟩ := Manifold.exists_diffeomorph_opens
    (fun x _ => Φ.isLocalDiffeomorph x) Φ.injective.injOn himg
  have hp : (o₀.restrictOpens V).Preserves (o.restrictOpens U) ψ :=
    Manifold.Orientation.preserves_restrictOpens_of_comp hψ
      (fun v => ψ.contMDiff.mdifferentiableAt (by simp))
      (fun x _ => Φ.contMDiff.mdifferentiableAt (by simp)) (fun x _ => ho x)
  exact ⟨ψ, hψ, hp, hp.of_inverse ψ.apply_symm_apply (ψ.contMDiff.mdifferentiable (by simp))
    (ψ.symm.contMDiff.mdifferentiable (by simp))⟩

/-- An ideal triangulation of `U` gives one of its preimage with the same sides. -/
theorem exists_idealTriangulation_preimage (ho : o₀.Preserves o Φ) (himg : Φ '' V = U)
    (Δ : Surface.IdealTriangulation U F E) :
    ∃ Δ₀ : Surface.IdealTriangulation V F E, Δ₀.side = Δ.side ∧
      ∀ f x, Φ (Δ₀.faceMap f x) = Δ.faceMap f x := by
  obtain ⟨ψ, hψ, -⟩ := exists_diffeomorph_restrict Φ ho himg
  refine ⟨Δ.congr ψ.symm.toHomeomorph, rfl, fun f x => ?_⟩
  rw [← hψ]
  exact congrArg Subtype.val (ψ.apply_symm_apply (Δ.faceMap f x))

variable {Δ₀ : Surface.IdealTriangulation V F E} {Δ : Surface.IdealTriangulation U F E}

omit [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Triangulations with the same sides have the same boundary edges. -/
theorem isBoundaryEdge_iff_of_side_eq (hside : Δ₀.side = Δ.side) (e : E) :
    Δ₀.IsBoundaryEdge e ↔ Δ.IsBoundaryEdge e := by
  simp only [Surface.IdealTriangulation.IsBoundaryEdge, hside]

/-- Triangulations with corresponding faces are smooth together. -/
theorem exists_isSmooth_iff (ho : o₀.Preserves o Φ) (himg : Φ '' V = U)
    (hface : ∀ f x, Φ (Δ₀.faceMap f x) = Δ.faceMap f x) :
    (∃ o' : Manifold.Orientation (𝓡∂ 2) V, o'.Preserves o₀ Subtype.val ∧
      Δ₀.IsSmooth (𝓡∂ 2) o') ↔
    ∃ o' : Manifold.Orientation (𝓡∂ 2) U, o'.Preserves o Subtype.val ∧
      Δ.IsSmooth (𝓡∂ 2) o' := by
  obtain ⟨ψ, hψ, hp, hp'⟩ := exists_diffeomorph_restrict Φ ho himg
  have hfm : ∀ f x, ψ (Δ₀.faceMap f x) = Δ.faceMap f x := fun f x =>
    Subtype.ext ((hψ _).trans (hface f x))
  constructor
  · rintro ⟨o', ho', hs⟩
    rw [Manifold.Orientation.eq_restrictOpens_of_preserves ho'] at hs
    refine ⟨o.restrictOpens U, o.restrictOpens_preserves U, ?_⟩
    obtain ⟨hdim, hf⟩ := hs.congr_diffeomorph ψ hp
    refine ⟨hdim, fun f => ?_⟩
    obtain ⟨g, hg, hrest⟩ := hf f
    exact ⟨g, fun p hp => (hg p hp).trans (hfm f _), hrest⟩
  · rintro ⟨o', ho', hs⟩
    rw [Manifold.Orientation.eq_restrictOpens_of_preserves ho'] at hs
    refine ⟨o₀.restrictOpens V, o₀.restrictOpens_preserves V, ?_⟩
    obtain ⟨hdim, hf⟩ := hs.congr_diffeomorph ψ.symm hp'
    refine ⟨hdim, fun f => ?_⟩
    obtain ⟨g, hg, hrest⟩ := hf f
    exact ⟨g, fun p hp => (hg p hp).trans
      ((congrArg ψ.symm (hfm f _).symm).trans (ψ.symm_apply_apply _)), hrest⟩

/-- The exponent of the simultaneous ends of a side is that of the image of the side. -/
theorem IsEdgeClass.IsSimultaneousExponent.image (ho : o₀.Preserves o Φ) (himg : Φ '' V = U)
    (hside : Δ₀.side = Δ.side) (hface : ∀ f x, Φ (Δ₀.faceMap f x) = Δ.faceMap f x)
    {f : F} {k : Fin 3} {h₀ h₁ : ℝ} {n : ℤ}
    (h : IsEdgeClass.IsSimultaneousExponent o₀ Δ₀ f k h₀ h₁ n) :
    IsEdgeClass.IsSimultaneousExponent o Δ f k h₀ h₁ n := by
  obtain ⟨ψ, hψ, -⟩ := exists_diffeomorph_restrict Φ ho himg
  have hfm : ∀ f x, ψ (Δ₀.faceMap f x) = Δ.faceMap f x := fun f x =>
    Subtype.ext ((hψ _).trans (hface f x))
  rcases h with ⟨hd, rfl⟩ | ⟨hne, o', hs, hsign⟩
  · refine Or.inl ⟨hd.imp_left ?_, rfl⟩
    obtain ⟨s₀, f₀, j₀, l₀, e₀⟩ := Δ₀
    obtain ⟨s₁, f₁, j₁, l₁, e₁⟩ := Δ
    obtain rfl : s₀ = s₁ := hside
    exact id
  obtain ⟨o'', ho'', -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) o' ψ
  refine Or.inr ⟨hne, o'', ?_, ?_⟩
  · obtain ⟨hdim, hf⟩ := hs.congr_diffeomorph ψ ho''
    refine ⟨hdim, fun f => ?_⟩
    obtain ⟨g, hg, hrest⟩ := hf f
    exact ⟨g, fun p hp => (hg p hp).trans (hfm f _), hrest⟩
  have hback := ho''.diffeomorph_symm
  have key : ∀ {a : Manifold.Orientation (𝓡∂ 2) S₀} {b : Manifold.Orientation (𝓡∂ 2) S},
      a.Preserves b Φ → (∀ p ∈ Δ₀.faceSet f, o'.PreservesAt a Subtype.val p) →
      ∀ p ∈ Δ.faceSet f, o''.PreservesAt b Subtype.val p := by
    rintro a b hab h' _ ⟨x, rfl⟩
    have hval : (Subtype.val : U → S) = (Φ ∘ Subtype.val) ∘ ψ.symm := funext fun q => by
      show (q : S) = Φ (ψ.symm q)
      rw [← hψ, ψ.apply_symm_apply]
    have hq : ψ.symm (Δ.faceMap f x) = Δ₀.faceMap f x := by
      rw [← hfm, ψ.symm_apply_apply]
    have hdv : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : V → S₀) (Δ₀.faceMap f x) :=
      contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
    rw [hval]
    refine Manifold.Orientation.PreservesAt.comp ?_ (hback _) ?_
      (ψ.symm.contMDiff.mdifferentiableAt (by simp))
    · rw [hq]
      exact Manifold.Orientation.PreservesAt.comp (hab _) (h' _ ⟨x, rfl⟩)
        (Φ.contMDiff.mdifferentiableAt (by simp)) hdv
    · rw [hq]
      exact (Φ.contMDiff.mdifferentiableAt (by simp)).comp _ hdv
  rcases hsign with ⟨hp, hn⟩ | ⟨hp, hn⟩
  · exact Or.inl ⟨key ho hp, hside ▸ hn⟩
  · exact Or.inr ⟨key (fun p => (ho p).neg_neg) hp, hside ▸ hn⟩

variable (hj : IsMarkedInclusion o₀ o (V : Set S₀)ᶜ (U : Set S)ᶜ Φ)
  (hinv : IsMarkedInclusion o (o₀) (U : Set S)ᶜ (V : Set S₀)ᶜ Φ.symm)

include hj in
/-- The image of a side arc is a side arc. -/
theorem IsEdgeClass.IsSideArc.image (hface : ∀ f x, Φ (Δ₀.faceMap f x) = Δ.faceMap f x)
    {f : F} {k : Fin 3} {a : ℝ × ℝ → S₀ × ℝ} (h : IsEdgeClass.IsSideArc Δ₀ f k a) :
    IsEdgeClass.IsSideArc Δ f k (Prod.map Φ (id : ℝ → ℝ) ∘ a) := by
  obtain ⟨c, hp, hmid, hinj, h0, h1⟩ := h
  refine ⟨c, ?_, fun t ht => ⟨(hmid t ht).1, fun s hs => ?_⟩, hinj, h0, h1⟩
  · have := hp.comp_prodMap hj.contMDiff hj.injective hj.preserves hj.mapsTo hj.boundary
      hj.component
    convert this using 2 with i
  · show Φ (a (t, s)).1 = _
    rw [(hmid t ht).2 s hs]
    exact hface f (c t)

include hinv in
/-- A side arc of the image comes from a side arc. -/
theorem IsEdgeClass.IsSideArc.preimage (hface : ∀ f x, Φ (Δ₀.faceMap f x) = Δ.faceMap f x)
    {f : F} {k : Fin 3} {a : ℝ × ℝ → S × ℝ} (h : IsEdgeClass.IsSideArc Δ f k a) :
    IsEdgeClass.IsSideArc Δ₀ f k (Prod.map Φ.symm (id : ℝ → ℝ) ∘ a) :=
  IsEdgeClass.IsSideArc.image Φ.symm hinv (fun f x => by rw [← hface, Φ.symm_apply_apply]) h

variable {R : Type*} [CommRing R] {v : Rˣ}

include hj hinv in
/-- The boundary of one surface goes to the boundary of the other. -/
theorem compl_subset_boundary_iff :
    (V : Set S₀)ᶜ ⊆ (𝓡∂ 2).boundary S₀ ↔ (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S := by
  constructor
  · intro h y hy
    simpa using hj.boundary _ (hinv.mapsTo y hy) (h (hinv.mapsTo y hy))
  · intro h x hx
    simpa using hinv.boundary _ (hj.mapsTo x hx) (h (hj.mapsTo x hx))

/-- The class of an edge goes to the class of that edge. -/
theorem IsEdgeClass.image (ho : o₀.Preserves o Φ) (himg : Φ '' V = U)
    (hside : Δ₀.side = Δ.side) (hface : ∀ f x, Φ (Δ₀.faceMap f x) = Δ.faceMap f x)
    (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) {e : E}
    {x : MullerSkein o₀ ((V : Set S₀)ᶜ) R (v ^ 2)} (h : IsEdgeClass o₀ v Δ₀ e x) :
    IsEdgeClass o v Δ e (map hj R (v ^ 2) x) := by
  obtain ⟨-, f, k, A, a, n, he, ha, hA, hx, hn⟩ := h
  refine ⟨hb, f, k, A.image hj, Prod.map Φ (id : ℝ → ℝ) ∘ a, n, hside ▸ he,
    ha.image Φ hj hface, ?_, ?_, hn.image Φ ho himg hside hface⟩
  · have h := (tangleImage_bandSystem (j := (Φ : S₀ → S)) (L := Unit) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => a) (fun _ _ => default))
    show Prod.map Φ (id : ℝ → ℝ) '' A.1.1 = _
    rw [hA]
    have h' := congrArg Prod.fst h
    simp only [tangleImage] at h'
    convert h' using 2 with i
  · rw [hx, map_smul, map_apply_mk]

include hinv in
/-- An element is the class of an edge exactly when its image is. -/
theorem isEdgeClass_map_iff (ho : o₀.Preserves o Φ) (himg : Φ '' V = U)
    (hside : Δ₀.side = Δ.side) (hface : ∀ f x, Φ (Δ₀.faceMap f x) = Δ.faceMap f x)
    {e : E} {x : MullerSkein o₀ ((V : Set S₀)ᶜ) R (v ^ 2)} :
    IsEdgeClass o v Δ e (map hj R (v ^ 2) x) ↔ IsEdgeClass o₀ v Δ₀ e x := by
  have hb := compl_subset_boundary_iff Φ hj hinv
  refine ⟨fun h => ?_, fun h => h.image Φ hj ho himg hside hface (hb.1 h.1)⟩
  have h' := IsEdgeClass.image Φ.symm hinv ho.diffeomorph_symm
    (by rw [← himg]; exact Φ.symm_image_image _) hside.symm
    (fun f x => by rw [← hface, Φ.symm_apply_apply]) (hb.2 h.1) h
  rwa [map_leftInverse hj hinv Φ.symm_apply_apply] at h'

include hj hinv in
/-- The triangulations of the two marked surfaces correspond. -/
theorem isTriangulation_iff_of_diffeomorph (ho : o₀.Preserves o Φ) (himg : Φ '' V = U)
    (hside : Δ₀.side = Δ.side) (hface : ∀ f x, Φ (Δ₀.faceMap f x) = Δ.faceMap f x) :
    IsTriangulation o₀ Δ₀ ↔ IsTriangulation o Δ := by
  have hv : (∀ p : Δ₀.Vertex, Δ₀.IsBoundaryVertex p) ↔ ∀ p : Δ.Vertex, Δ.IsBoundaryVertex p := by
    obtain ⟨ψ, hψ, -⟩ := exists_diffeomorph_restrict Φ ho himg
    obtain ⟨s₀, f₀, j₀, l₀, h₀⟩ := Δ₀
    obtain ⟨s₁, f₁, j₁, l₁, h₁⟩ := Δ
    obtain rfl : s₀ = s₁ := hside
    exact Iff.rfl
  refine and_congr Iff.rfl (and_congr (compl_subset_boundary_iff Φ hj hinv) (and_congr hv
    (and_congr (exists_isSmooth_iff Φ ho himg hface) (and_congr ?_ (and_congr ?_ ?_)))))
  · refine forall_congr' fun e => ⟨?_, ?_⟩
    · rintro ⟨f, k, a, he, ha⟩
      exact ⟨f, k, _, hside ▸ he, ha.image Φ hj hface⟩
    · rintro ⟨f, k, a, he, ha⟩
      exact ⟨f, k, _, hside ▸ he, ha.preimage Φ hinv hface⟩
  · exact ⟨fun _ => Φ.toHomeomorph.t2Space, fun _ => Φ.symm.toHomeomorph.t2Space⟩
  · exact ⟨fun _ => Φ.toHomeomorph.compactSpace, fun _ => Φ.symm.toHomeomorph.compactSpace⟩

variable {K : Type*} [DivisionRing K] [Algebra R K]
  (φ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K)

include hinv in
/-- The skew fields of fractions correspond. -/
theorem isSkewFieldOfFractions_comp_map_iff :
    IsSkewFieldOfFractions (φ.comp (map hj R (v ^ 2))).toRingHom ↔
      IsSkewFieldOfFractions φ.toRingHom := by
  have hl := map_leftInverse (R := R) hj hinv Φ.symm_apply_apply (v ^ 2)
  have hr := map_leftInverse (R := R) hinv hj Φ.apply_symm_apply (v ^ 2)
  constructor
  · rintro ⟨hi, hfrac⟩
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · rw [← hr a, ← hr b]
      refine congrArg _ (hi ?_)
      show φ (map hj R (v ^ 2) _) = φ (map hj R (v ^ 2) _)
      rwa [hr, hr]
    · obtain ⟨a, b, hb, rfl⟩ := hfrac x
      exact ⟨map hj R (v ^ 2) a, map hj R (v ^ 2) b,
        fun h => hb (by rw [← hl b, h, map_zero]), rfl⟩
  · rintro ⟨hi, hfrac⟩
    refine ⟨hi.comp (Function.LeftInverse.injective hl), fun x => ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := hfrac x
    refine ⟨map hinv R (v ^ 2) a, map hinv R (v ^ 2) b,
      fun h => hb (by rw [← hr b, h, map_zero]), ?_⟩
    show φ a * (φ b)⁻¹ = φ (map hj R (v ^ 2) _) * (φ (map hj R (v ^ 2) _))⁻¹
    rw [hr, hr]

include hinv in
/-- The localized skein algebras correspond. -/
theorem isLocalizedAlgebra_comp_map_iff (ho : o₀.Preserves o Φ) (himg : Φ '' V = U)
    (hside : Δ₀.side = Δ.side) (hface : ∀ f x, Φ (Δ₀.faceMap f x) = Δ.faceMap f x)
    (L : Subalgebra R K) :
    IsLocalizedAlgebra o₀ v Δ₀ (φ.comp (map hj R (v ^ 2))) L ↔
      IsLocalizedAlgebra o v Δ φ L := by
  have hr := map_leftInverse (R := R) hinv hj Φ.apply_symm_apply (v ^ 2)
  have hrange : range (φ.comp (map hj R (v ^ 2))) = range φ := by
    rw [AlgHom.coe_comp, Function.Surjective.range_comp (Function.RightInverse.surjective hr)]
  have hset : (fun a => ((φ.comp (map hj R (v ^ 2))) a)⁻¹) ''
        {x | ∃ e, Δ₀.IsBoundaryEdge e ∧ IsEdgeClass o₀ v Δ₀ e x} =
      (fun a => (φ a)⁻¹) '' {x | ∃ e, Δ.IsBoundaryEdge e ∧ IsEdgeClass o v Δ e x} := by
    ext y
    constructor
    · rintro ⟨x, ⟨e, he, hx⟩, rfl⟩
      exact ⟨_, ⟨e, (isBoundaryEdge_iff_of_side_eq hside e).1 he,
        (isEdgeClass_map_iff Φ hj hinv ho himg hside hface).2 hx⟩, rfl⟩
    · rintro ⟨x, ⟨e, he, hx⟩, rfl⟩
      refine ⟨map hinv R (v ^ 2) x, ⟨e, (isBoundaryEdge_iff_of_side_eq hside e).2 he,
        (isEdgeClass_map_iff Φ hj hinv ho himg hside hface).1 ?_⟩, ?_⟩
      · rwa [hr]
      · show (φ (map hj R (v ^ 2) _))⁻¹ = _
        rw [hr]
  refine and_congr (isTriangulation_iff_of_diffeomorph Φ hj hinv ho himg hside hface)
    (and_congr (isSkewFieldOfFractions_comp_map_iff Φ hj hinv φ) ?_)
  rw [IsLocalizedAlgebra.adjoinInv, IsLocalizedAlgebra.adjoinInv, hrange, hset]

include hinv in
/-- The seeds of the triangulations correspond. -/
theorem isTriangulationSeed_comp_map_iff [Fintype F] [Fintype E] [DecidableEq E]
    (ho : o₀.Preserves o Φ) (himg : Φ '' V = U) (hside : Δ₀.side = Δ.side)
    (hface : ∀ f x, Φ (Δ₀.faceMap f x) = Δ.faceMap f x) {ex : Finset E}
    (Sd : Cluster.QuantumSeed v K ex) :
    IsTriangulationSeed o₀ v Δ₀ (φ.comp (map hj R (v ^ 2))) Sd ↔
      IsTriangulationSeed o v Δ φ Sd := by
  have hr := map_leftInverse (R := R) hinv hj Φ.apply_symm_apply (v ^ 2)
  have hiff : ∀ e x, IsEdgeClass o v Δ e (map hj R (v ^ 2) x) ↔ IsEdgeClass o₀ v Δ₀ e x :=
    fun e x => isEdgeClass_map_iff Φ hj hinv ho himg hside hface
  have hseed : ∀ y : E → K, IsTriangulationSeed.IsSeedOf Sd Δ₀ y ↔
      IsTriangulationSeed.IsSeedOf Sd Δ y := by
    obtain ⟨s₀, f₀, j₀, l₀, h₀⟩ := Δ₀
    obtain ⟨s₁, f₁, j₁, l₁, h₁⟩ := Δ
    obtain rfl : s₀ = s₁ := hside
    exact fun y => Iff.rfl
  refine and_congr (isTriangulation_iff_of_diffeomorph Φ hj hinv ho himg hside hface)
    (and_congr (isSkewFieldOfFractions_comp_map_iff Φ hj hinv φ) (and_congr ?_ ?_))
  · exact forall_congr' fun e => ⟨fun ⟨x, hx⟩ => ⟨_, (hiff e x).2 hx⟩,
      fun ⟨x, hx⟩ => ⟨map hinv R (v ^ 2) x, (hiff e _).1 (by rwa [hr])⟩⟩
  · constructor
    · intro h x hx
      have := h (fun e => map hinv R (v ^ 2) (x e))
        (fun e => (hiff e _).1 (by rw [hr]; exact hx e))
      rw [hseed] at this
      simpa only [AlgHom.comp_apply, hr] using this
    · intro h x hx
      exact (hseed _).2 (h (fun e => map hj R (v ^ 2) (x e)) fun e => (hiff e _).2 (hx e))

end Skein.MullerSkein
