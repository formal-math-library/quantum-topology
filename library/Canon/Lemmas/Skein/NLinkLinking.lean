/-
The linking functional on the skein module of a marked 3-manifold without marking inside `ℝ³`.
-/
import Canon.Lemmas.Skein.NLinkSkein
import Canon.Lemmas.Skein.RibbonLinkingFunctional
import Canon.Lemmas.Skein.HalfPlaneBand

/-!
# The linking functional on `N`-links without ends

Let `(M, ∅)` be a marked 3-manifold without marking, and let `ι` be a smooth injective
orientation-preserving map of `M` into Euclidean 3-space.  An `N`-link of `M` has no arcs, and
its image under `ι` is a framed link of `ℝ³`.  For a unit `q` of a commutative ring with
`q ^ 12 = 1` the linking value `(-q² - q⁻²) ^ c * (-q³) ^ σ` of this link, with `c` its number of
components and `σ` its total self-linking number modulo `4`, is an invariant of `N`-isotopy which
satisfies the skein relation and the trivial loop relation of the skein module of `(M, ∅)`.  It
induces a linear functional on the skein module.

At a primitive twelfth root of unity the values are units and the two smoothings of every
crossing have opposite values, so that the skein relation with `q` and `q⁻¹` exchanged fails for
every skein triple.  The closed half-space has such a map `ι` for each of its orientations.

## Main definitions and results

* `Skein.FramedLink.numComponentsB_union_tiltedBand`,
  `Skein.FramedLink.selfLinking_union_tiltedBand`: adding a tilted annulus inside an oriented
  coordinate ball which misses a framed link of `ℝ³` adds one component and keeps the total
  self-linking number.
* `Skein.NLinkLinking.link`, `Skein.NLinkLinking.value`: the framed link of `ℝ³` of an `N`-link
  without ends, and its linking value.
* `Skein.NLinkLinking.exists_linearMap`: the linear functional on the skein module.
* `Skein.NLinkLinking.mk_ne_inv_smul_add_smul`: the skein relation with the weights exchanged
  fails at a primitive twelfth root of unity.
* `Skein.NLinkLinking.exists_embedding_halfSpace`: the closed half-space with any orientation
  has a smooth injective orientation-preserving map into `ℝ³`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### Adding a tilted annulus to a framed link of `ℝ³` -/

section Tilted

variable {K K' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The image of a tilted band under an oriented coordinate ball lies in the image of the
standard ball. -/
theorem bandSet_comp_tiltedBand_subset (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (a : ℝ) : bandSet (fun _ : Fin 1 => fun p => ψ (tiltedBand a p)) ⊆ ψ '' standardBall := by
  rintro x ⟨-, s, t, ht, rfl⟩
  exact mem_image_of_mem ψ (tiltedBand_mem_standardBall a ht)

/-- Let `ψ` be an oriented coordinate ball of `ℝ³` whose image of the standard ball misses the
framed link `K'`.  If the framed link `K` is the union of `K'` and the image under `ψ` of a
tilted band, then an isotopy of bands joins the union of `K'` and the image of the standard flat
annulus to `K`: the cross-sections of the band are turned back. -/
theorem FramedLink.exists_bandIsotopic_union_tiltedBand
    (hψ : IsOrientedBall (Manifold.Orientation.euclidean 3) ψ)
    (hdisj : Disjoint (ψ '' standardBall) (K' : Set (EuclideanSpace ℝ (Fin 3)))) (a : ℝ)
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      (K' : Set (EuclideanSpace ℝ (Fin 3))) ∪
        bandSet (fun _ : Fin 1 => fun p => ψ (tiltedBand a p))) :
    ∃ K₀ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsTrivialUnion (Manifold.Orientation.euclidean 3) K' K₀ ∧ K₀.BandIsotopic K := by
  obtain ⟨n, b, hb, hK'⟩ := K'.exists_bands
  have hK' : (K' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b := hK'
  have hd : ∀ u : ℝ, Disjoint (bandSet b)
      (bandSet (fun _ : Fin 1 => fun p => ψ (tiltedBand u p))) := fun u =>
    (hdisj.mono_left (bandSet_comp_tiltedBand_subset ψ u)).symm.mono_left hK'.ge
  have hfam : ∀ u : ℝ, IsBandFamily (𝓡 3)
      (Fin.append b (fun _ : Fin 1 => fun p => ψ (tiltedBand u p))) := fun u =>
    hb.append (SkeinModule.isBandFamily_comp_tiltedBand hψ u) (hd u)
  have hset : bandSet (fun _ : Fin 1 => fun p => ψ (tiltedBand 0 p)) = ψ '' standardAnnulus := by
    rw [bandSet_comp ψ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  refine ⟨⟨(K' : Set (EuclideanSpace ℝ (Fin 3))) ∪ ψ '' standardAnnulus, n + 1, _, hfam 0, by
      rw [bandSet_append, hK', hset]⟩, ⟨ψ, hψ, hdisj, rfl⟩,
    n + 1, fun u => Fin.append b (fun _ : Fin 1 => fun p => ψ (tiltedBand (u * a) p)),
    contMDiff_bands_append (F := fun _ => b)
      (F' := fun u => fun _ : Fin 1 => fun p => ψ (tiltedBand (u * a) p))
      (contMDiff_bands_const hb) (fun _ => ?_), fun u _ => hfam (u * a), ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => tiltedBand (q.1 * a) q.2 :=
      contDiff_tiltedBand.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
    exact hψ.1.comp h1.contMDiff
  · show (K' : Set (EuclideanSpace ℝ (Fin 3))) ∪ ψ '' standardAnnulus =
      bandSet (Fin.append b fun _ : Fin 1 => fun p => ψ (tiltedBand (0 * a) p))
    rw [zero_mul, bandSet_append, hK', hset]
  · show (K : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet (Fin.append b fun _ : Fin 1 => fun p => ψ (tiltedBand (1 * a) p))
    rw [one_mul, bandSet_append, hK, hK']

/-- Adding a tilted annulus inside an oriented coordinate ball of `ℝ³` which misses a framed
link raises the number of components by one. -/
theorem FramedLink.numComponentsB_union_tiltedBand
    (hψ : IsOrientedBall (Manifold.Orientation.euclidean 3) ψ)
    (hdisj : Disjoint (ψ '' standardBall) (K' : Set (EuclideanSpace ℝ (Fin 3)))) (a : ℝ)
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      (K' : Set (EuclideanSpace ℝ (Fin 3))) ∪
        bandSet (fun _ : Fin 1 => fun p => ψ (tiltedBand a p))) :
    K.numComponentsB = K'.numComponentsB + 1 := by
  obtain ⟨K₀, htriv, hiso⟩ := FramedLink.exists_bandIsotopic_union_tiltedBand hψ hdisj a hK
  rw [← hiso.isotopic.numComponents_eq, htriv.numComponentsB]

/-- Adding a tilted annulus inside an oriented coordinate ball of `ℝ³` which misses a framed
link does not change the total self-linking number modulo `4`. -/
theorem FramedLink.selfLinking_union_tiltedBand
    (hψ : IsOrientedBall (Manifold.Orientation.euclidean 3) ψ)
    (hdisj : Disjoint (ψ '' standardBall) (K' : Set (EuclideanSpace ℝ (Fin 3)))) (a : ℝ)
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) =
      (K' : Set (EuclideanSpace ℝ (Fin 3))) ∪
        bandSet (fun _ : Fin 1 => fun p => ψ (tiltedBand a p))) :
    K.selfLinking = K'.selfLinking := by
  obtain ⟨K₀, htriv, hiso⟩ := FramedLink.exists_bandIsotopic_union_tiltedBand hψ hdisj a hK
  rw [← hiso.selfLinking_eq, htriv.selfLinking_eq]

end Tilted

namespace NLinkLinking

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {S : MarkedThreeManifold M ∅} {ι : M → EuclideanSpace ℝ (Fin 3)}

/-! ### `N`-links without ends are framed links -/

/-- Without marking an `N`-link has no arcs. -/
theorem arcs_eq_zero {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
    (h : IsNLinkParam S c a) : m = 0 := by
  by_contra hm
  exact (h.2 ⟨0, Nat.pos_of_ne_zero hm⟩ 0 (by simp) 0 (by simp)).1

/-- Without marking the points of an `N`-link are swept out by a family of annuli. -/
theorem exists_isBandFamily (L : NLink S) :
    ∃ (n : ℕ) (c : Fin n → ℝ × ℝ → M), IsBandFamily (𝓡∂ 3) c ∧ L.carrier = bandSet c := by
  obtain ⟨n, m, c, a, h, hL⟩ := L.exists_bands
  obtain rfl := arcs_eq_zero h
  exact ⟨n, c, h.1.1, hL.trans (bandSystemSet_fin_zero_right c a)⟩

variable (hι : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ι) (hinj : Function.Injective ι)
  (ho : S.orientation.Preserves (Manifold.Orientation.euclidean 3) ι)

/-- The framed link of `ℝ³` of an `N`-link of a marked 3-manifold without marking: its image
under a smooth injective orientation-preserving map into `ℝ³`. -/
def link (L : NLink S) : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨ι '' L.carrier, by
    obtain ⟨n, c, hc, hL⟩ := exists_isBandFamily L
    exact ⟨n, fun i p => ι (c i p), hc.comp_of_preserves hι hinj ho, by rw [hL, bandSet_comp]⟩⟩

/-- The points of the framed link of an `N`-link. -/
theorem coe_link (L : NLink S) :
    (link hι hinj ho L : Set (EuclideanSpace ℝ (Fin 3))) = ι '' L.carrier :=
  rfl

/-- `N`-isotopic `N`-links have framed links of `ℝ³` joined by an isotopy of bands. -/
theorem bandIsotopic_link {L L' : NLink S} (h : L.Isotopic L') :
    (link hι hinj ho L).BandIsotopic (link hι hinj ho L') := by
  obtain ⟨n, m, c, a, hsm, hpar, hL, hL'⟩ := h
  obtain rfl := arcs_eq_zero (hpar 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨n, fun u i p => ι (c u i p), fun i => hι.comp (hsm.1 i),
    fun u hu => (hpar u hu).1.1.comp_of_preserves hι hinj ho, ?_, ?_⟩
  · rw [coe_link, hL, bandSystemSet_fin_zero_right, bandSet_comp]
  · rw [coe_link, hL', bandSystemSet_fin_zero_right, bandSet_comp]

variable (R : Type*) [CommRing R] (q : Rˣ)

/-- The linking value of an `N`-link without ends: the element `(-q² - q⁻²) ^ c * (-q³) ^ σ`,
with `c` the number of components of the `N`-link and `σ` the total self-linking number modulo
`4` of its framed link of `ℝ³`. -/
def value (L : NLink S) : R :=
  linkingValue R q 1 (link hι hinj ho L)

variable {R q}

/-- `N`-isotopic `N`-links have the same linking value. -/
theorem value_eq_of_isotopic {L L' : NLink S} (h : L.Isotopic L') :
    value hι hinj ho R q L = value hι hinj ho R q L' := by
  have hb := bandIsotopic_link hι hinj ho h
  unfold value linkingValue
  rw [hb.isotopic.numComponents_eq, hb.selfLinking_eq]

/-- The linking value of an `N`-link without points is `1`. -/
theorem value_of_carrier_eq_empty {L : NLink S} (hL : L.carrier = ∅) :
    value hι hinj ho R q L = 1 := by
  have h : link hι hinj ho L = ∅ :=
    FramedLink.ext (by rw [coe_link, hL]; exact image_empty _)
  rw [value, h, linkingValue_empty]

/-! ### The crossing -/

/-- **The table of a skein triple.**  For a skein triple of `N`-links without ends, the numbers
of components `c` and the total self-linking numbers `σ` modulo `4` of the framed links of `ℝ³`
are related as in one of the three rows of the table of `Skein.linkingValue_skein` for the sign
`1`. -/
theorem link_cases {L LA LB : NLink S} (h : NLink.IsSkeinTriple S L LA LB) :
    ((link hι hinj ho LA).numComponentsB + 1 = (link hι hinj ho L).numComponentsB ∧
        (link hι hinj ho LB).numComponentsB + 1 = (link hι hinj ho L).numComponentsB ∧
        (link hι hinj ho LA).selfLinking = (link hι hinj ho L).selfLinking - (1 : ℤ) ∧
        (link hι hinj ho LB).selfLinking = (link hι hinj ho L).selfLinking + (1 : ℤ)) ∨
      ((link hι hinj ho LA).numComponentsB = (link hι hinj ho L).numComponentsB + 1 ∧
        (link hι hinj ho LB).numComponentsB = (link hι hinj ho L).numComponentsB ∧
        (link hι hinj ho LA).selfLinking = (link hι hinj ho L).selfLinking - (1 : ℤ) ∧
        (link hι hinj ho LB).selfLinking = (link hι hinj ho L).selfLinking - (1 : ℤ)) ∨
      ((link hι hinj ho LA).numComponentsB = (link hι hinj ho L).numComponentsB ∧
        (link hι hinj ho LB).numComponentsB = (link hι hinj ho L).numComponentsB + 1 ∧
        (link hι hinj ho LA).selfLinking = (link hι hinj ho L).selfLinking + (1 : ℤ) ∧
        (link hι hinj ho LB).selfLinking = (link hι hinj ho L).selfLinking + (1 : ℤ)) := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hpar, hLc, hover, hunder⟩, hP, hA, hB, houtA, houtB⟩ := h
  obtain rfl := arcs_eq_zero hpar
  have hφ' := hφ.comp hι hinj ho
  have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ →
      IsCrossStrip (fun i p => ι (c i p)) (ι ∘ φ) σ := by
    rintro σ (⟨i, t₀, c₁, e₁, hc, he, hh⟩ | ⟨j, -⟩)
    · exact ⟨i, t₀, c₁, e₁, hc, he, fun t ht s hs => congrArg ι (hh t ht s hs)⟩
    · exact j.elim0
  have key : ∀ (U : Set M) (P : Set (EuclideanSpace ℝ (Fin 3))),
      U ∩ φ '' standardBall = φ '' (P ∩ standardBall) →
      ι '' U ∩ (ι ∘ φ) '' standardBall = (ι ∘ φ) '' (P ∩ standardBall) := by
    intro U P hU
    rw [image_comp, image_comp, ← image_inter hinj, hU]
  have keyd : ∀ U V : Set M, U \ φ '' standardBall = V \ φ '' standardBall →
      ι '' U \ (ι ∘ φ) '' standardBall = ι '' V \ (ι ∘ φ) '' standardBall := by
    intro U V hUV
    rw [image_comp, ← image_sdiff hinj, ← image_sdiff hinj, hUV]
  exact ribbonTriple_selfLinking_cases hφ'.contDiff hφ'.2.2 (e := 1) (Or.inl rfl)
    (fun p => by rw [Int.cast_one, one_mul]; exact hφ'.det3_pos p)
    (hpar.1.1.comp_of_preserves hι hinj ho)
    (by rw [coe_link, hLc, bandSystemSet_fin_zero_right, bandSet_comp])
    (hstrip _ hover) (hstrip _ hunder)
    (key _ _ hP) (key _ _ hA) (key _ _ hB) (keyd _ _ houtA) (keyd _ _ houtB)

/-- **The skein relation for the linking values.**  If `q ^ 12 = 1`, the linking values of a
skein triple of `N`-links without ends satisfy `f L = q f L_A + q⁻¹ f L_B`. -/
theorem value_crossing (hq : q ^ 12 = 1) {L LA LB : NLink S}
    (h : NLink.IsSkeinTriple S L LA LB) :
    value hι hinj ho R q L =
      (q : R) * value hι hinj ho R q LA + ((q⁻¹ : Rˣ) : R) * value hι hinj ho R q LB :=
  linkingValue_skein hq (Or.inl rfl) (link_cases hι hinj ho h)

/-! ### The trivial loop -/

/-- **The trivial loop relation for the linking values.**  If the `N`-link `L` without ends is
the union of the `N`-link `L'` and a trivial loop, then `f L = -(q² + q⁻²) f L'`. -/
theorem value_loop {L' L : NLink S} (h : NLink.IsTrivialLoopUnion S L' L) :
    value hι hinj ho R q L =
      -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) *
        value hι hinj ho R q L') := by
  obtain ⟨φ, hφ, hdisj, hL⟩ := h
  have hφ' : IsOrientedBall (Manifold.Orientation.euclidean 3) (ι ∘ φ) := hφ.comp hι hinj ho
  have hd : Disjoint ((ι ∘ φ) '' standardBall)
      (link hι hinj ho L' : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [image_comp, coe_link]
    exact (disjoint_image_iff hinj).2 hdisj
  have hK : (link hι hinj ho L : Set (EuclideanSpace ℝ (Fin 3))) =
      (link hι hinj ho L' : Set (EuclideanSpace ℝ (Fin 3))) ∪
        bandSet (fun _ : Fin 1 => fun p => (ι ∘ φ) (tiltedBand (Real.pi / 2) p)) := by
    rw [coe_link, coe_link, hL, image_union, bandSet_comp (ι ∘ φ) fun _ : Fin 1 =>
      tiltedBand (Real.pi / 2), bandSet_tiltedBand_pi_div_two, image_comp]
    rfl
  exact linkingValue_trivialUnion 1
    (FramedLink.numComponentsB_union_tiltedBand hφ' hd _ hK)
    (FramedLink.selfLinking_union_tiltedBand hφ' hd _ hK)

/-! ### The linear functional -/

variable (S R q) in
/-- **The linking functional.**  If `q ^ 12 = 1`, there is a linear functional on the skein
module of a marked 3-manifold without marking inside `ℝ³` whose value on the class of an
`N`-link is its linking value `(-q² - q⁻²) ^ c * (-q³) ^ σ`. -/
theorem exists_linearMap (hq : q ^ 12 = 1) :
    ∃ F : NLinkSkein S R q →ₗ[R] R,
      ∀ L : NLink S, F (NLinkSkein.mk S R q L) = value hι hinj ho R q L :=
  NLinkSkein.exists_lift S R q (value hι hinj ho R q)
    (fun _ _ h => value_eq_of_isotopic hι hinj ho h)
    (fun _ _ _ h => value_crossing hι hinj ho hq h)
    (fun _ _ h => value_loop hι hinj ho h)
    (fun _ _ h => by
      obtain ⟨n, m, c, a, j, -, hpar, -⟩ := h
      obtain rfl := arcs_eq_zero hpar
      exact j.elim0)

variable (S R q) in
include hι hinj ho in
/-- **The linking functional at a primitive twelfth root of unity.**  If `q⁴ - q² + 1 = 0`,
there is a linear functional on the skein module of a marked 3-manifold without marking inside
`ℝ³` which is a unit on the class of every `N`-link, is `1` on the class of the empty `N`-link,
and takes opposite values on the two smoothings of every skein triple. -/
theorem exists_linearMap_of_primitive (hq : (q : R) ^ 4 - (q : R) ^ 2 + 1 = 0) :
    ∃ F : NLinkSkein S R q →ₗ[R] R,
      (∀ L : NLink S, IsUnit (F (NLinkSkein.mk S R q L))) ∧
      (∀ L : NLink S, L.carrier = ∅ → F (NLinkSkein.mk S R q L) = 1) ∧
      ∀ L LA LB : NLink S, NLink.IsSkeinTriple S L LA LB →
        F (NLinkSkein.mk S R q LB) = -F (NLinkSkein.mk S R q LA) := by
  have h6 : (q : R) ^ 6 = -1 := by linear_combination ((q : R) ^ 2 + 1) * hq
  have hq12 : q ^ 12 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination ((q : R) ^ 6 - 1) * h6
  obtain ⟨F, hF⟩ := exists_linearMap S hι hinj ho R q hq12
  refine ⟨F, fun L => ?_, fun L hL => ?_, fun L LA LB h => ?_⟩
  · rw [hF]
    exact RibbonLinking.isUnit_linkingValue hq _
  · rw [hF, value_of_carrier_eq_empty hι hinj ho hL]
  · rw [hF, hF]
    exact RibbonLinking.linkingValue_smoothings hq (link_cases hι hinj ho h)

variable (S R q) in
include hι hinj ho in
/-- **The skein relation tells `q` from `q⁻¹`.**  Let `q` be a primitive twelfth root of unity
of the ring: `q⁴ - q² + 1 = 0` and `q⁶ ≠ 1`.  In the skein module of a marked 3-manifold without
marking inside `ℝ³`, the class of a crossing is not `q⁻¹ L_A + q L_B`: the relation with the
weights of the two smoothings exchanged fails for every skein triple. -/
theorem mk_ne_inv_smul_add_smul (hq : (q : R) ^ 4 - (q : R) ^ 2 + 1 = 0)
    (h6 : (q : R) ^ 6 ≠ 1) {L LA LB : NLink S} (h : NLink.IsSkeinTriple S L LA LB) :
    NLinkSkein.mk S R q L ≠
      ((q⁻¹ : Rˣ) : R) • NLinkSkein.mk S R q LA + (q : R) • NLinkSkein.mk S R q LB := by
  obtain ⟨F, hunit, -, hopp⟩ := exists_linearMap_of_primitive S hι hinj ho R q hq
  set a : R := (q : R) with ha
  set b : R := ((q⁻¹ : Rˣ) : R) with hb
  have hab : a * b = 1 := by
    rw [ha, hb, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h6' : a ^ 6 = -1 := by linear_combination (a ^ 2 + 1) * hq
  have hsq : a ^ 2 + b ^ 2 = 1 := by
    linear_combination b ^ 2 * hq + (-(a ^ 3 * b) - a ^ 2 + a * b + 1) * hab
  intro heq
  have h1 := congrArg F (NLinkSkein.mk_skein S R q h)
  have h2 := congrArg F heq
  rw [map_add, map_smul, map_smul, hopp L LA LB h, smul_eq_mul, smul_eq_mul] at h1 h2
  have h3 : (2 : R) * F (NLinkSkein.mk S R q LA) = 0 := by
    have hu : (a - b) * (b - a) = 1 := by linear_combination -hsq + 2 * hab
    linear_combination (a - b) * h1 - (a - b) * h2 -
      (2 * F (NLinkSkein.mk S R q LA)) * hu
  have two : (2 : R) = 0 := (hunit LA).mul_left_eq_zero.1 h3
  apply h6
  rw [h6']
  linear_combination -two

end NLinkLinking

/-! ### The closed half-space -/

namespace NLinkLinking

/-- The closed half-space of dimension three, with any orientation, has a smooth injective
orientation-preserving map into `ℝ³` with its standard orientation: the inclusion, or the
inclusion followed by a reflection. -/
theorem exists_embedding_halfSpace
    (o : Manifold.Orientation (𝓡∂ 3) (EuclideanHalfSpace 3)) :
    ∃ ι : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3), ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ι ∧
      Function.Injective ι ∧ o.Preserves (Manifold.Orientation.euclidean 3) ι := by
  have hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (fun x : EuclideanHalfSpace 3 => x.val) :=
    (𝓡∂ 3).contMDiff
  have hbij : ∀ x : EuclideanHalfSpace 3,
      Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (fun x : EuclideanHalfSpace 3 => x.val) x) := by
    intro x
    have h : HasMFDerivAt (𝓡∂ 3) (𝓡 3) (fun x : EuclideanHalfSpace 3 => x.val) x
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := (𝓡∂ 3).hasMFDerivAt
    rw [h.mfderiv]
    exact Function.bijective_id
  have hprop : ∀ o' : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      o.PreservesAt o' (fun x : EuclideanHalfSpace 3 => x.val) 0 →
        o.Preserves o' (fun x : EuclideanHalfSpace 3 => x.val) := fun o' h x =>
    h.of_isPreconnected isPreconnected_univ (fun y _ => (hval y).of_le (by simp))
      (fun y _ => hbij y) (mem_univ 0) (mem_univ x)
  rcases Manifold.Orientation.preservesAt_or_neg o (Manifold.Orientation.euclidean 3) (hbij 0)
    with h | h
  · exact ⟨_, hval, Subtype.val_injective, hprop _ h⟩
  · have hrev := hprop _ h
    refine ⟨fun x => ballReflection x.val, ballReflection.contDiff.contMDiff.comp hval,
      ballReflection.injective.comp Subtype.val_injective, fun x => ?_⟩
    have hd1 : MDifferentiableAt (𝓡 3) (𝓡 3) ballReflection x.val :=
      (ballReflection.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt (𝓡∂ 3) (𝓡 3) (fun x : EuclideanHalfSpace 3 => x.val) x :=
      hval.mdifferentiableAt (by simp)
    have h1 : (-(Manifold.Orientation.euclidean 3)).PreservesAt
        (Manifold.Orientation.euclidean 3) ballReflection x.val :=
      Manifold.Orientation.preservesAt_neg_left_iff.2 (preserves_neg_ballReflection _)
    exact h1.comp (hrev x) hd1 hd2

end NLinkLinking

end Skein
