/-
Ambient isotopies which fix the complement of the interior of a region, and the pictures of the
relative skein relations.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Local
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.Relative.Push

/-!
# Ambient isotopies of a region and the relative skein relations

Let `N` be a region of the manifold `W` and `Z` a set which contains the complement of the
topological interior of `N` and the boundary points of `W`.  A diffeomorphism of `W` which fixes
every point of `Z` carries `N` onto itself and fixes its boundary, so it carries the relative
framed links of `N` to relative framed links of `N`; a smooth family of such diffeomorphisms
moves every relative framed link through an isotopy of bands.  The pictures of the two skein
relations follow: a skein triple, with its coordinate ball, its bands and its three links, goes
to a skein triple, and a union with a trivial knot to a union with a trivial knot.

Ambient isotopies which fix a set are produced by `Skein.IsotopyCarriesFixing`; this file reads
them as families of diffeomorphisms.

## Main definitions

* `Skein.IsRelSkeinTripleAt o N ξ φ b a Lp L0 Li`: the three links form a relative skein triple
  with the coordinate ball `φ` and the bands `b`, `a` of `Lp` (`Skein.Directed.IsRelSkeinTriple`
  with its data named).

## Main results

* `Skein.IsotopyCarriesFixing.exists_diffeomorph_family`: the diffeomorphisms of the times of an
  isotopy which fixes a set.
* `Skein.IsRelLinkParam.comp_of_fixing`, `Skein.Directed.IsRelLink.image_of_fixing`,
  `Skein.Directed.IsRelLink.relBandIsotopic_image_of_fixing`: relative framed links under
  diffeomorphisms which fix the complement of the interior of the region and the boundary of the
  manifold.
* `Skein.IsRelSkeinTripleAt.image_of_fixing`, `Skein.image_union_annulus_of_fixing`: the
  pictures of the skein relations under such diffeomorphisms.
-/

open scoped Manifold ContDiff

open Set Function

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- **The diffeomorphisms of an isotopy which fixes a set.**  If `f` is carried to `f'` on `A`
by an ambient isotopy which fixes the set `Z`, there is a family of diffeomorphisms `Θ u` of the
manifold, smooth in the time `u` and the point together, which starts at the identity, fixes
every point of `Z` at all times and sends `f x` to `f' x` at the time `1`, for every `x ∈ A`. -/
theorem IsotopyCarriesFixing.exists_diffeomorph_family {α : Type*} {Z : Set W} {A : Set α}
    {f f' : α → W} (h : IsotopyCarriesFixing I Z A f f') :
    ∃ Θ : ℝ → W ≃ₘ⟮I, I⟯ W, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Θ z.1 z.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ u, ∀ x ∈ Z, Θ u x = x) ∧ ∀ x ∈ A, Θ 1 (f x) = f' x := by
  obtain ⟨Φ, h1, h0, -, hZ, hA⟩ := h
  have h1' : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    have := h1 (Φ.symm p)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  have e : ∀ u x, Φ (u, x) = (u, (Φ (u, x)).2) := fun u x => Prod.ext (h1 (u, x)) rfl
  have e' : ∀ u x, Φ.symm (u, x) = (u, (Φ.symm (u, x)).2) := fun u x =>
    Prod.ext (h1' (u, x)) rfl
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × W => (Φ z).2 :=
    contMDiff_snd.comp Φ.contMDiff
  have hsm' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × W => (Φ.symm z).2 :=
    contMDiff_snd.comp Φ.symm.contMDiff
  refine ⟨fun u =>
    { toFun := fun x => (Φ (u, x)).2
      invFun := fun x => (Φ.symm (u, x)).2
      left_inv := fun x => by
        change (Φ.symm (u, (Φ (u, x)).2)).2 = x
        rw [← e u x, Φ.symm_apply_apply]
      right_inv := fun x => by
        change (Φ (u, (Φ.symm (u, x)).2)).2 = x
        rw [← e' u x, Φ.apply_symm_apply]
      contMDiff_toFun := hsm.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hsm'.comp (contMDiff_const.prodMk contMDiff_id) },
    hsm, fun x => ?_, fun u x hx => ?_, fun x hx => ?_⟩
  · change (Φ (0, x)).2 = x
    rw [h0]
  · change (Φ (u, x)).2 = x
    rw [hZ u x hx]
  · change (Φ (1, f x)).2 = f' x
    rw [hA x hx]

omit [ChartedSpace H W] in
/-- A bijection of `W` which fixes every point outside the interior of `N` carries `N` onto
itself. -/
theorem image_eq_of_fixing {N Z : Set W} {Ξ : W → W} (hΞ : Bijective Ξ)
    (hZ : ∀ x ∈ Z, Ξ x = x) (hN : (interior N)ᶜ ⊆ Z) : Ξ '' N = N := by
  have hmem : ∀ x, x ∉ Z → x ∈ N := fun x hx =>
    interior_subset (by_contra fun hxi => hx (hN hxi))
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hxZ : x ∈ Z
    · rwa [hZ x hxZ]
    · exact hmem _ fun hc => hxZ (by
        have := hΞ.1 (hZ _ hc)
        rwa [this] at hc)
  · intro hy
    by_cases hyZ : y ∈ Z
    · exact ⟨y, hy, hZ y hyZ⟩
    · obtain ⟨x, rfl⟩ := hΞ.2 y
      exact ⟨x, hmem x fun hc => hyZ (by rwa [hZ x hc]), rfl⟩

/-- The boundary of a region lies in every set which contains the complement of its interior
and the boundary of the manifold. -/
theorem regionBoundary_subset_of_fixing {N Z : Set W} (hN : (interior N)ᶜ ⊆ Z)
    (hbd : I.boundary W ⊆ Z) : regionBoundary I N ⊆ Z := by
  rintro x (hx | hx)
  · exact hN hx.2
  · exact hbd hx.2

variable [T2Space W] [IsManifold I ∞ W] {N Z : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **Parametrised relative framed links under a diffeomorphism which fixes the boundary.**  A
diffeomorphism of `W` which fixes every point outside the interior of the region `N` and every
boundary point of `W` carries the bands of a relative framed link of `N` to the bands of a
relative framed link of `N`. -/
theorem IsRelLinkParam.comp_of_fixing {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) (Ξ : W ≃ₘ⟮I, I⟯ W)
    (hZ : ∀ x ∈ Z, Ξ x = x) (hN : (interior N)ᶜ ⊆ Z) (hbd : I.boundary W ⊆ Z) :
    IsRelLinkParam I N ξ (fun i p => Ξ (b i p)) (fun j p => Ξ (a j p)) := by
  have hB := regionBoundary_subset_of_fixing (I := I) hN hbd
  have himg : Ξ '' N = N := image_eq_of_fixing Ξ.bijective hZ hN
  refine h.comp_left Ξ.contMDiff Ξ.injective.injOn
    (fun x _ => injective_mfderiv_of_leftInverse (Ξ.contMDiff.mdifferentiableAt (by simp))
      (Ξ.symm.contMDiff.mdifferentiableAt (by simp)) Ξ.symm_apply_apply)
    (fun x hx hx' => ⟨?_, fun hc => hx' ?_⟩) (fun x hx hx' => ?_)
    fun i t _ _ hx' => hZ _ (hB hx')
  · rw [← himg]
    exact mem_image_of_mem _ (h.subset hx)
  · have he : Ξ x = x := Ξ.injective (hZ _ (hB hc))
    rwa [he] at hc
  · rw [hZ x (hB hx')]
    exact ⟨h.subset hx, hx'⟩

/-- **Relative framed links under a diffeomorphism which fixes the boundary.**  A diffeomorphism
of `W` which fixes every point outside the interior of the region `N` and every boundary point
of `W` carries the relative framed links of `N` to relative framed links of `N`. -/
theorem Directed.IsRelLink.image_of_fixing {L : Set W}
    (hL : Directed.IsRelLink I N ξ L) (Ξ : W ≃ₘ⟮I, I⟯ W)
    (hZ : ∀ x ∈ Z, Ξ x = x) (hN : (interior N)ᶜ ⊆ Z) (hbd : I.boundary W ⊆ Z) :
    Directed.IsRelLink I N ξ (Ξ '' L) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  exact ⟨n, m, _, _, hp.comp_of_fixing Ξ hZ hN hbd, by
    rw [image_union, bandSet_comp, arcSet_map]⟩

/-- **Ambient isotopies which fix the boundary give isotopies of bands.**  A family of
diffeomorphisms `Θ u` of `W`, smooth in the time `u` and the point together, which starts at the
identity and fixes at all times every point outside the interior of the region `N` and every
boundary point of `W`, moves every relative framed link `L` of `N` to `Θ 1 '' L` through an
isotopy of bands. -/
theorem Directed.IsRelLink.relBandIsotopic_image_of_fixing {L : Set W}
    (hL : Directed.IsRelLink I N ξ L)
    (Θ : ℝ → W ≃ₘ⟮I, I⟯ W)
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × W => Θ z.1 z.2) (h0 : ∀ x, Θ 0 x = x)
    (hZ : ∀ u, ∀ x ∈ Z, Θ u x = x) (hN : (interior N)ᶜ ⊆ Z) (hbd : I.boundary W ⊆ Z) :
    Directed.RelBandIsotopic I N ξ L (Θ 1 '' L) := by
  have h := hL.relBandIsotopic_image_diffeomorph Θ hΘ
    (fun u _ => image_eq_of_fixing (Θ u).bijective (hZ u) hN)
    fun u _ x hx => hZ u x (regionBoundary_subset_of_fixing hN hbd hx)
  have e : Θ 0 '' L = L := by
    rw [image_congr fun x _ => h0 x, image_id']
  rwa [e] at h

omit [T2Space W] [IsManifold I ∞ W] in
/-- A diffeomorphism of `W` which fixes every point outside the interior of `N` carries the
interior of `N` onto itself. -/
theorem image_interior_eq_of_fixing (Ξ : W ≃ₘ⟮I, I⟯ W) (hZ : ∀ x ∈ Z, Ξ x = x)
    (hN : (interior N)ᶜ ⊆ Z) : Ξ '' interior N = interior N := by
  have himg : Ξ '' N = N := image_eq_of_fixing Ξ.bijective hZ hN
  have h := Ξ.toHomeomorph.image_interior N
  have e : (Ξ.toHomeomorph : W → W) = Ξ := rfl
  rw [e, himg] at h
  exact h

variable {o : Manifold.Orientation I W}

/-- The relative framed links `Lp`, `L0`, `Li` of the region `N` form a skein triple with the
oriented coordinate ball `φ` and the bands `b`, `a` of `Lp`: this is
`Skein.Directed.IsRelSkeinTriple` with its data named. -/
def IsRelSkeinTripleAt (o : Manifold.Orientation I W) (N : Set W) (ξ : Fin k → ℝ → W)
    (φ : EuclideanSpace ℝ (Fin 3) → W) {n m : ℕ} (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) (Lp L0 Li : Set W) : Prop :=
  Directed.IsRelLink I N ξ L0 ∧ Directed.IsRelLink I N ξ Li ∧ IsOrientedBall o φ ∧
    φ '' standardBall ⊆ interior N ∧ IsRelLinkParam I N ξ b a ∧ Lp = bandSet b ∪ arcSet a ∧
    (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) ∧
    (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip) ∧
    Lp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
    Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
    Lp \ φ '' standardBall = L0 \ φ '' standardBall ∧
    Lp \ φ '' standardBall = Li \ φ '' standardBall

/-- A relative skein triple is a relative skein triple with some coordinate ball and some bands
of its first link. -/
theorem isRelSkeinTriple_iff_exists {Lp L0 Li : Set W} :
    Directed.IsRelSkeinTriple o N ξ Lp L0 Li ↔
      ∃ (φ : EuclideanSpace ℝ (Fin 3) → W) (n m : ℕ) (b : Fin n → ℝ × ℝ → W)
        (a : Fin m → ℝ × ℝ → W), IsRelSkeinTripleAt o N ξ φ b a Lp L0 Li := by
  constructor
  · rintro ⟨h0, hi, φ, hφ, hφN, ⟨n, m, b, a, hp, hLp, ho, hu⟩, h1, h2, h3, h4, h5⟩
    exact ⟨φ, n, m, b, a, h0, hi, hφ, hφN, hp, hLp, ho, hu, h1, h2, h3, h4, h5⟩
  · rintro ⟨φ, n, m, b, a, h0, hi, hφ, hφN, hp, hLp, ho, hu, h1, h2, h3, h4, h5⟩
    exact ⟨h0, hi, φ, hφ, hφN, ⟨n, m, b, a, hp, hLp, ho, hu⟩, h1, h2, h3, h4, h5⟩

/-- **A relative skein triple under a diffeomorphism which fixes the boundary.**  Let `Ξ` be a
diffeomorphism of `W` which fixes every point outside the interior of the region `N` and every
boundary point of `W`, and which carries the coordinate ball `φ` of a relative skein triple to
the oriented coordinate ball `φ'`, point by point on the standard ball.  Then the images of the
three links form a relative skein triple with the ball `φ'` and the images of the bands. -/
theorem IsRelSkeinTripleAt.image_of_fixing {φ φ' : EuclideanSpace ℝ (Fin 3) → W} {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {Lp L0 Li : Set W}
    (h : IsRelSkeinTripleAt o N ξ φ b a Lp L0 Li) (Ξ : W ≃ₘ⟮I, I⟯ W)
    (hZ : ∀ x ∈ Z, Ξ x = x) (hN : (interior N)ᶜ ⊆ Z) (hbd : I.boundary W ⊆ Z)
    (hφ' : IsOrientedBall o φ') (hball : ∀ z ∈ standardBall, Ξ (φ z) = φ' z) :
    IsRelSkeinTripleAt o N ξ φ' (fun i p => Ξ (b i p)) (fun j p => Ξ (a j p)) (Ξ '' Lp)
      (Ξ '' L0) (Ξ '' Li) := by
  obtain ⟨h0, hi, -, hφN, hp, hLp, ho, hu, h1, h2, h3, h4, h5⟩ := h
  have hΞ : Injective Ξ := Ξ.injective
  have hsub : ∀ A ⊆ standardBall, Ξ '' (φ '' A) = φ' '' A := fun A hA => by
    rw [image_image]
    exact image_congr fun z hz => hball z (hA hz)
  have hB := hsub standardBall subset_rfl
  have himg : Ξ '' N = N := image_eq_of_fixing Ξ.bijective hZ hN
  have hover : ∀ {p : ℝ × ℝ}, p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 →
      Ξ (φ (overStrip p)) = φ' (overStrip p) := fun hp' =>
    hball _ (overStrip_mem_standardBall hp')
  have hunder : ∀ {p : ℝ × ℝ}, p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 →
      Ξ (φ (underStrip p)) = φ' (underStrip p) := fun hp' =>
    hball _ (underStrip_mem_standardBall hp')
  refine ⟨h0.image_of_fixing Ξ hZ hN hbd, hi.image_of_fixing Ξ hZ hN hbd, hφ', ?_,
    hp.comp_of_fixing Ξ hZ hN hbd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hB, ← image_interior_eq_of_fixing Ξ hZ hN]
    exact image_mono hφN
  · rw [hLp, image_union, bandSet_comp, arcSet_map]
  · rcases ho with ⟨i, t₀, c, e, hc, he, hs⟩ | ⟨j, t₀, c, e, hc, he, hs⟩
    · exact Or.inl ⟨i, t₀, c, e, hc, he, fun t ht s hs' =>
        (congrArg Ξ (hs t ht s hs')).trans (hover ⟨ht, hs'⟩)⟩
    · exact Or.inr ⟨j, t₀, c, e, hc, he, fun t ht s hs' =>
        ⟨(hs t ht s hs').1, (hs t ht s hs').2.1,
          (congrArg Ξ (hs t ht s hs').2.2).trans (hover ⟨ht, hs'⟩)⟩⟩
  · rcases hu with ⟨i, t₀, c, e, hc, he, hs⟩ | ⟨j, t₀, c, e, hc, he, hs⟩
    · exact Or.inl ⟨i, t₀, c, e, hc, he, fun t ht s hs' =>
        (congrArg Ξ (hs t ht s hs')).trans (hunder ⟨ht, hs'⟩)⟩
    · exact Or.inr ⟨j, t₀, c, e, hc, he, fun t ht s hs' =>
        ⟨(hs t ht s hs').1, (hs t ht s hs').2.1,
          (congrArg Ξ (hs t ht s hs').2.2).trans (hunder ⟨ht, hs'⟩)⟩⟩
  · rw [← hB, ← image_inter hΞ, h1, hsub _ inter_subset_right]
  · rw [← hB, ← image_inter hΞ, h2, hsub _ inter_subset_right]
  · rw [← hB, ← image_inter hΞ, h3, hsub _ inter_subset_right]
  · rw [← hB, ← image_sdiff hΞ, ← image_sdiff hΞ, h4]
  · rw [← hB, ← image_sdiff hΞ, ← image_sdiff hΞ, h5]

omit [T2Space W] [IsManifold I ∞ W] in
/-- **A union with a trivial knot under a diffeomorphism which fixes the boundary.**  Let `L'`
be the union of the relative framed link `L` of the region `N` and the standard flat annulus of
the oriented coordinate ball `φ`, whose standard ball lies in the interior of `N` and misses
`L`.  Let `Ξ` be a diffeomorphism of `W` which fixes every point outside the interior of `N` and
every boundary point of `W`, and which carries `φ` to the oriented coordinate ball `φ'`, point
by point on the standard ball.  Then `Ξ '' L'` is the union of `Ξ '' L` and the standard flat
annulus of `φ'`, whose standard ball lies in the interior of `N` and misses `Ξ '' L`. -/
theorem image_union_annulus_of_fixing {L : Set W}
    {φ φ' : EuclideanSpace ℝ (Fin 3) → W} (hφN : φ '' standardBall ⊆ interior N)
    (hd : Disjoint (φ '' standardBall) L) (Ξ : W ≃ₘ⟮I, I⟯ W) (hZ : ∀ x ∈ Z, Ξ x = x)
    (hN : (interior N)ᶜ ⊆ Z) (hball : ∀ z ∈ standardBall, Ξ (φ z) = φ' z) :
    φ' '' standardBall ⊆ interior N ∧ Disjoint (φ' '' standardBall) (Ξ '' L) ∧
      Ξ '' (L ∪ φ '' standardAnnulus) = Ξ '' L ∪ φ' '' standardAnnulus := by
  have hsub : ∀ A ⊆ standardBall, Ξ '' (φ '' A) = φ' '' A := fun A hA => by
    rw [image_image]
    exact image_congr fun z hz => hball z (hA hz)
  have hB := hsub standardBall subset_rfl
  have himg : Ξ '' N = N := image_eq_of_fixing Ξ.bijective hZ hN
  refine ⟨?_, ?_, ?_⟩
  · rw [← hB, ← image_interior_eq_of_fixing Ξ hZ hN]
    exact image_mono hφN
  · rw [← hB]
    exact (disjoint_image_iff Ξ.injective).2 hd
  · rw [image_union, hsub _ standardAnnulus_subset_standardBall]

end Skein
