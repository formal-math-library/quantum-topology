/-
The diagonal over an open subset of the domain of a chart.
-/
import Canon.Lemmas.OpenCochains.QuadClass
import Canon.Lemmas.RelativeCohomology.Excision

/-!
# The diagonal over an open subset of the domain of a chart

Let `U` be a subset of a Hausdorff space `M` and `j : U × (ℂ × ℂ) → M` a map with `j (x, 0) = x` for
which `(x, z) ↦ (x, j (x, z))` is an open embedding into `U × M`: a neighbourhood of the diagonal
over `U`.  By excision, for every subset `W` of `U` the pair of `W × M` and the points off the
diagonal has the relative cohomology of the pair of `(W × ℂ) × ℂ` and the points off the zero
section.

## Main definitions

* `TopManifold.offDiagonal M`: the points of `M × M` off the diagonal.
* `TopManifold.diagonalChart`: the map `(W × ℂ) × ℂ → W × M`.

## Main results

* `TopManifold.bijective_map_diagonalChart`.
-/

open AlgebraicTopology OpenCochains Set Topology

namespace TopManifold

/-- The points of `M × M` off the diagonal. -/
abbrev offDiagonal (M : Type) : Set (M × M) := (diagonal M)ᶜ

variable (M : Type) [TopologicalSpace M]

/-- The first projection of `M × M`. -/
abbrev firstProj : C(M × M, M) := ⟨Prod.fst, continuous_fst⟩

variable {M} {U : Set M} {j : ↥U × (ℂ × ℂ) → M}
  (hj : IsOpenEmbedding fun p : ↥U × (ℂ × ℂ) => ((p.1, j p) : ↥U × M))
  (h0 : ∀ x, j (x, 0) = x) {W : Set M} (hW : W ⊆ U)

/-- The neighbourhood of the diagonal over a subset `W` of `U`, as a map from `(W × ℂ) × ℂ`. -/
def diagonalChart : C((↥W × ℂ) × ℂ, ↥(firstProj M ⁻¹' W)) where
  toFun p := ⟨(p.1.1.1, j (⟨p.1.1.1, hW p.1.1.2⟩, (p.1.2, p.2))), p.1.1.2⟩
  continuous_toFun := by
    have h : Continuous j := continuous_snd.comp hj.continuous
    fun_prop

/-- The part over `W`, in `U × M`. -/
private def overPair (y : ↥(firstProj M ⁻¹' W)) : ↥U × M := (⟨y.1.1, hW y.2⟩, y.1.2)

omit hj in
private theorem continuous_overPair : Continuous (overPair hW) := by
  unfold overPair
  fun_prop

/-- The neighbourhood of the diagonal is embedded. -/
theorem isEmbedding_diagonalChart : IsEmbedding (diagonalChart hj hW) := by
  refine IsEmbedding.of_comp (diagonalChart hj hW).continuous (continuous_overPair hW) ?_
  exact hj.isEmbedding.comp (((IsEmbedding.inclusion hW).prodMap IsEmbedding.id).comp
    (Homeomorph.prodAssoc ↥W ℂ ℂ).isEmbedding)

/-- The neighbourhood of the diagonal is open. -/
theorem isOpen_range_diagonalChart : IsOpen (range (diagonalChart hj hW)) := by
  have e : range (diagonalChart hj hW) =
      overPair hW ⁻¹' range fun p : ↥U × (ℂ × ℂ) => ((p.1, j p) : ↥U × M) := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(⟨p.1.1.1, hW p.1.1.2⟩, (p.1.2, p.2)), rfl⟩
    · rintro ⟨p, hp⟩
      have h1 : p.1 = ⟨y.1.1, hW y.2⟩ := congrArg Prod.fst hp
      have h2 : j p = y.1.2 := congrArg Prod.snd hp
      refine ⟨((⟨y.1.1, y.2⟩, p.2.1), p.2.2), Subtype.ext (Prod.ext rfl ?_)⟩
      rw [← h2]
      exact congrArg j (Prod.ext h1.symm rfl)
  rw [e]
  exact hj.isOpen_range.preimage (continuous_overPair hW)

include h0 in
/-- A point of the neighbourhood is off the diagonal when it is off the zero section. -/
theorem preimage_diagonalChart :
    offDouble ↥W = diagonalChart hj hW ⁻¹' (Subtype.val ⁻¹' offDiagonal M) := by
  ext p
  rw [mem_offDouble_iff, mem_offQuad_iff]
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · change p.1.1.1 = j (_, (p.1.2, p.2))
    rw [h, h0]
  · change p.1.1.1 = j (_, (p.1.2, p.2)) at h
    have h' := hj.injective (a₁ := (⟨p.1.1.1, hW p.1.1.2⟩, (p.1.2, p.2)))
      (a₂ := (⟨p.1.1.1, hW p.1.1.2⟩, 0)) (Prod.ext rfl (by rw [h0, ← h]))
    exact congrArg Prod.snd h'

include h0 in
/-- The neighbourhood and the points off the diagonal cover the part over `W`. -/
theorem interior_range_diagonalChart_union [T2Space M] :
    interior (range (diagonalChart hj hW)) ∪
      interior (Subtype.val ⁻¹' offDiagonal M : Set ↥(firstProj M ⁻¹' W)) = univ := by
  rw [(isOpen_range_diagonalChart hj hW).interior_eq,
    (isClosed_diagonal.isOpen_compl.preimage continuous_subtype_val).interior_eq]
  refine eq_univ_of_forall fun y => ?_
  by_cases h : y.1.1 = y.1.2
  · exact Or.inl ⟨((⟨y.1.1, y.2⟩, 0), 0), Subtype.ext (Prod.ext rfl ((h0 _).trans h))⟩
  · exact Or.inr h

include h0 in
/-- **Excision at the diagonal.**  The neighbourhood of the diagonal has the relative cohomology of
the whole part over `W`, relative to the points off the diagonal. -/
theorem bijective_map_diagonalChart [T2Space M] (R : Type) [CommRing R] (n : ℕ)
    (hm : MapsTo (diagonalChart hj hW) (offDouble ↥W)
      (Subtype.val ⁻¹' offDiagonal M : Set ↥(firstProj M ⁻¹' W))) :
    Function.Bijective (relativeCohomology.map R R n (diagonalChart hj hW) hm) := by
  have key := relativeCohomology.bijective_map_excision R R (diagonalChart hj hW)
    (isEmbedding_diagonalChart hj hW) (Subtype.val ⁻¹' offDiagonal M)
    (interior_range_diagonalChart_union hj h0 hW) n
  have e := preimage_diagonalChart hj h0 hW
  generalize offDouble ↥W = S at hm e
  subst e
  exact key hm

/-! ### The fibres -/

/-- The neighbourhood of a point `x` of `U` given by the fibre over `x`. -/
def fibreChart (x : ↥U) : C(ℂ × ℂ, M) where
  toFun z := j (x, z)
  continuous_toFun := by
    have h : Continuous j := continuous_snd.comp hj.continuous
    fun_prop

include h0 in
/-- A point of the fibre is not `x` when it is not the origin. -/
theorem preimage_fibreChart (x : ↥U) : offQuad = fibreChart hj x ⁻¹' ({x.1}ᶜ : Set M) := by
  ext z
  rw [mem_offQuad_iff]
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · change j (x, z) = x.1
    rw [h, h0]
  · change j (x, z) = x.1 at h
    exact congrArg Prod.snd (hj.injective (a₁ := (x, z)) (a₂ := (x, 0))
      (Prod.ext rfl (h.trans (h0 x).symm)))

include h0 in
/-- **Excision at a point.**  The fibre over `x` has the relative cohomology of `M`, relative to
the points different from `x`. -/
theorem bijective_map_fibreChart [T1Space M] (R : Type) [CommRing R] (n : ℕ) (x : ↥U)
    (hm : MapsTo (fibreChart hj x) offQuad ({x.1}ᶜ : Set M)) :
    Function.Bijective (relativeCohomology.map R R n (fibreChart hj x) hm) := by
  have hc : Continuous fun y : M => ((x, y) : ↥U × M) := by fun_prop
  have hemb : IsEmbedding (fibreChart hj x) :=
    IsEmbedding.of_comp (fibreChart hj x).continuous hc
      (hj.isEmbedding.comp (isEmbedding_prodMkRight x))
  have hr : IsOpen (range (fibreChart hj x)) := by
    have e : range (fibreChart hj x) = (fun y : M => ((x, y) : ↥U × M)) ⁻¹'
        range fun p : ↥U × (ℂ × ℂ) => ((p.1, j p) : ↥U × M) := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨(x, z), rfl⟩
      · rintro ⟨p, hp⟩
        have h1 : p.1 = x := congrArg Prod.fst hp
        have h2 : j p = y := congrArg Prod.snd hp
        exact ⟨p.2, (congrArg j (show (x, p.2) = p from Prod.ext h1.symm rfl)).trans h2⟩
    rw [e]
    exact hj.isOpen_range.preimage hc
  have key := relativeCohomology.bijective_map_excision R R (fibreChart hj x) hemb ({x.1}ᶜ : Set M)
    (by
      rw [hr.interior_eq, isOpen_compl_singleton.interior_eq]
      refine eq_univ_of_forall fun y => ?_
      by_cases h : y = x.1
      · exact Or.inl ⟨0, (h0 x).trans h.symm⟩
      · exact Or.inr h) n
  have e := preimage_fibreChart hj h0 x
  generalize offQuad = S at hm e
  subst e
  exact key hm

end TopManifold
