/-
A listed manifold as one half of a gluing, with numbers of discs and sides carried along.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.HalfCut
import Canon.Manifold3.Hierarchy.Proofs.First.DoubleGluing

/-!
# Numbers on one half of the double

The tetrahedra of a manifold with boundary, doubled, make a gluing in which the manifold is the
union of one copy.  Numbers of discs and sides that agree on edges give flat coordinates with a
choice of sides there, so what is known of flat surfaces in gluings can be read in the manifold.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_flatHalf`.
* `NormalSurfaces.Haken.Hierarchy.mem_flatSlab_iff_of_placeMap`.
-/

open Set Function Topology AbstractSimplicialComplex TetrahedralGluing NormalSurface
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

/-- The level of a type depends only on the numbers in the tetrahedron. -/
theorem discLevel_congr {τ σ : Type} {x : τ × Fin 10 → ℕ} {z : σ × Fin 10 → ℕ} {t : τ} {s : σ}
    (h : ∀ k, z (s, k) = x (t, k)) (k : Fin 7) (y : Fin 4 → ℝ) :
    discLevel z s k y = discLevel x t k y := by
  simp [discLevel, cornerLevel, squareLevel, edgeGaps, edgeCount, arcSum, h]

/-- The bands depend only on the numbers in the tetrahedron. -/
theorem flatBand_eq_of_coord_eq {τ σ : Type} {x : τ × Fin 10 → ℕ} {z : σ × Fin 10 → ℕ} {t : τ}
    {s : σ} (h : ∀ k, z (s, k) = x (t, k)) (R : Set ℝ) : flatBand z s R = flatBand x t R := by
  ext v
  simp [flatBand, discLevel_congr h, h]

variable {d : ℕ × List (List ℕ)} {m : ℕ} {V : Fin m → Fin 4 → Fin (d.1 + 1)}
  {x : Fin m × Fin 10 → ℕ} {ν : Fin m × Fin 7 × ℕ → Bool}

/-- **A listed manifold is one half of a gluing** to which numbers and sides carry over. -/
theorem exists_flatHalf
    (hspace : Manifold3.tetrahedraSpace d =
      ⋃ t, (fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ)
    (hM : TopManifold.IsTopologicalManifold 3 (Manifold3.tetrahedraSpace d))
    (hx : IsLabelledNumbers V x) (hν : IsEdgeSideChoice V x ν) :
    ∃ (g : TetrahedralGluing (Fin (m + m))) (z : Fin (m + m) × Fin 10 → ℕ)
      (μ : Fin (m + m) × Fin 10 × ℕ → ZMod 2) (i : Manifold3.tetrahedraSpace d → g.space),
      IsFlatCoordinates g z ∧ IsSideChoice g z μ ∧ IsClosedEmbedding i ∧
      (∀ t k, z (Fin.castAdd m t, k) = x (t, k)) ∧
      range i = (⋃ u ∈ range (Fin.castAdd m), range (toSpace g u)) ∧
      ∀ (t : Fin m) (v : stdSimplex ℝ (Fin 4)) (p : Manifold3.tetrahedraSpace d),
        placeMap V t v = (p : Fin (d.1 + 1) → ℝ) → i p = toSpace g (Fin.castAdd m t) v := by
  classical
  have hV := hx.label_injective
  have hset : Injective (tetraSet V) := fun t u h => hx.eq_of_range_eq t u (by
    simpa [tetraSet] using congrArg (fun s : Finset (Fin (d.1 + 1)) => (s : Set (Fin (d.1 + 1)))) h)
  have hX : Manifold3.tetrahedraSpace d = (tetraSpan V).space := by
    rw [hspace, space_tetraSetComplex]
    exact iUnion_congr fun t => image_placeMap_eq_closedFace hV t
  let e : Manifold3.tetrahedraSpace d ≃ₜ (tetraSpan V).space := Homeomorph.setCongr hX
  have hM' := hM.of_homeomorph e
  obtain ⟨hone, -, -⟩ := degree_triangle hV hset hM'
  obtain ⟨g, hg, hsame, -, -⟩ := exists_doublePairing hV hone
  obtain ⟨fold, sec, hfold, hsecfold, hsec, -⟩ := exists_fold_sections hV hset hM' hg hsame
  have hπ : ∀ f b, b ≠ f.2 →
      V (sideOf (g.partner f).1).2 (g.vertexMap f b) = V (sideOf f.1).2 b :=
    fun f b hb => (hg f.1 f.2).2 b hb
  obtain ⟨μ, hμ⟩ := hν.exists_isSideChoice_fold (g := g) (π := fun u => (sideOf u).2) hπ hx
  let i : C(Manifold3.tetrahedraSpace d, g.space) := (sec false).comp ⟨e, e.continuous⟩
  have hplace : ∀ (t : Fin m) (v : stdSimplex ℝ (Fin 4)) (p : Manifold3.tetrahedraSpace d),
      placeMap V t v = (p : Fin (d.1 + 1) → ℝ) → i p = toSpace g (Fin.castAdd m t) v := by
    intro t v p hp
    have h : fold (Quot.mk g.Glued ⟨sideCopy false t, v⟩) = e p :=
      Subtype.ext ((hfold false t v).trans hp)
    exact (congrArg (sec false) h).symm.trans (hsecfold false t v)
  have : CompactSpace (Manifold3.tetrahedraSpace d) := isCompact_iff_compactSpace.1 (hspace ▸
    isCompact_iUnion fun t => isCompact_univ.image
      ((placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val))
  have := g.t2Space_space
  refine ⟨g, _, μ, i, hx.isFlatCoordinates_fold (g := g) (π := fun u => (sideOf u).2) hπ, hμ,
    i.continuous.isClosedEmbedding
    ((LeftInverse.injective (hsec false)).comp e.injective), fun t k => ?_,
    Subset.antisymm ?_ ?_, hplace⟩
  · show x ((sideOf (sideCopy false t)).2, k) = _
    rw [sideOf_sideCopy]
  · rintro _ ⟨p, rfl⟩
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using p.2
    exact mem_iUnion₂.2 ⟨_, mem_range_self t, v, (hplace t v p hv).symm⟩
  · simp only [iUnion_subset_iff]
    rintro _ ⟨t, rfl⟩ _ ⟨v, rfl⟩
    exact ⟨⟨placeMap V t v, hspace ▸ mem_iUnion.2 ⟨t, v, mem_univ _, rfl⟩⟩,
      hplace t v _ rfl⟩

/-- **Flat sets and slabs are read in the half.** -/
theorem mem_flatSlab_iff_of_placeMap {g : TetrahedralGluing (Fin (m + m))}
    {z : Fin (m + m) × Fin 10 → ℕ} (hz : IsFlatCoordinates g z)
    (hzx : ∀ t k, z (Fin.castAdd m t, k) = x (t, k))
    {i : Manifold3.tetrahedraSpace d → g.space}
    (hi : ∀ (t : Fin m) (v : stdSimplex ℝ (Fin 4)) (p : Manifold3.tetrahedraSpace d),
      placeMap V t v = (p : Fin (d.1 + 1) → ℝ) → i p = toSpace g (Fin.castAdd m t) v)
    {R : Set ℝ} (hneg : ∀ r ∈ R, -r ∈ R) (hsmall : ∀ r ∈ R, |r| < 1 / 2) {t : Fin m}
    {v : stdSimplex ℝ (Fin 4)} {p : Manifold3.tetrahedraSpace d}
    (hp : placeMap V t v = (p : Fin (d.1 + 1) → ℝ)) :
    i p ∈ flatSlab g z R ↔ v ∈ flatBand x t R := by
  rw [hi t v p hp, ← flatBand_eq_of_coord_eq (hzx t) R]
  exact Set.ext_iff.1 (hz.tetrahedronPart_flatSlab hneg hsmall _) v

end NormalSurfaces.Haken.Hierarchy
