import Canon.Lemmas.Links3.Proofs.QuantumGroup.CoordinateBasis
import Canon.Lemmas.Skein.BigonIso
import Canon.Other.Proofs.Lemmas.Skein.Bigon.CanonicalBasis
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.InjectiveValues
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.LeftEnds

/-!
# The stated skein algebra of the bigon and its canonical basis

The stated skein algebra `Canon.Skein.BigonSkeinAlgebra` of the disc with two marked points on its
boundary, in which tangles are framed curves, is isomorphic to the official one of the strip
`[0, 1] × ℝ`, in which tangles are systems of bands, by one isomorphism that takes each single arc
with signs on its two ends to the same arc.  It takes parallel arcs to parallel arcs and the
canonical basis of Costantino and Lê to the official canonical basis.

## Main definitions and results

* `Published3.Links.BigonAlgebra.equiv`: the isomorphism, with
  `Published3.Links.BigonAlgebra.eq_equiv_of_arc`: it is determined by the four arcs.
* `Published3.Links.BigonAlgebra.equiv_parallelArcs`: parallel arcs go to parallel arcs.
* `Published3.Links.BigonAlgebra.image_canonicalBasis`: the canonical bases correspond.
-/

noncomputable section

open Canon Canon.Skein

namespace Published3.Links.BigonAlgebra

open BigonSkeinAlgebra QuantumGroup
open _root_.Skein (StatedSkein)

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- The quantum coordinate algebra is the stated skein algebra of the bigon, the entry in row `ν`
and column `μ` being the arc with the signs `ν` on the left and `μ` on the right. -/
def ofCoordinates : CoordinateSL2 (u ^ 4) ≃ₐ[R] BigonSkeinAlgebra u :=
  AlgEquiv.ofBijective (fromEntries u) ⟨injective_fromEntries u, surjective_fromEntries⟩

/-- The official isomorphism of the stated skein algebra of the bigon with the quantum coordinate
algebra. -/
def officialEquiv : StatedSkein _root_.Skein.Bigon.orientation R u ≃ₐ[R] OqSL2 R (u ^ 4) :=
  (_root_.Skein.Bigon.exists_algEquiv_oqSL2 R u).choose

/-- The isomorphism of the two stated skein algebras of the bigon. -/
def equiv : BigonSkeinAlgebra u ≃ₐ[R] StatedSkein _root_.Skein.Bigon.orientation R u :=
  ((ofCoordinates u).symm.trans (CoordinateBasis.equiv (u ^ 4))).trans (officialEquiv u).symm

/-- **Single arcs.**  The isomorphism takes the arc with the signs `ν` on the left edge and `μ` on
the right edge to the official arc with these states. -/
theorem equiv_arc (ν μ : ℤˣ) : equiv u (arc u ν μ) = _root_.Skein.Bigon.arcs R u ![ν] ![μ] := by
  obtain ⟨ha, hb, hc, hd⟩ := (_root_.Skein.Bigon.exists_algEquiv_oqSL2 R u).choose_spec
  obtain ⟨ga, gb, gc, gd⟩ := CoordinateBasis.equiv_gen (R := R) (u ^ 4)
  have h : (ofCoordinates u).symm (arc u ν μ) = standardEntry (u ^ 4) ν μ :=
    (AlgEquiv.symm_apply_eq _).2 (fromEntries_standardEntry ν μ).symm
  refine (AlgEquiv.symm_apply_eq (officialEquiv u)).2 ?_
  show CoordinateBasis.equiv (u ^ 4) ((ofCoordinates u).symm (arc u ν μ)) = _
  rw [h]
  rcases Int.units_eq_one_or ν with rfl | rfl <;> rcases Int.units_eq_one_or μ with rfl | rfl
  · exact ga.trans ha.symm
  · exact gb.trans hb.symm
  · exact gc.trans hc.symm
  · exact gd.trans hd.symm

/-- The isomorphism is determined by its values on the four arcs. -/
theorem eq_equiv_of_arc
    {f : BigonSkeinAlgebra u →ₐ[R] StatedSkein _root_.Skein.Bigon.orientation R u}
    (hf : ∀ ν μ, f (arc u ν μ) = _root_.Skein.Bigon.arcs R u ![ν] ![μ]) :
    f = (equiv u).toAlgHom := by
  have key : f.comp (ofCoordinates u).toAlgHom = (equiv u).toAlgHom.comp
      (ofCoordinates u).toAlgHom := CoordinateSL2.algHom_ext fun x => by
    obtain ⟨ν, μ, h⟩ : ∃ ν μ : ℤˣ, CoordinateSL2.gen x = standardEntry (u ^ 4) ν μ := by
      obtain rfl | rfl | rfl | rfl := x.eq_or
      exacts [⟨1, 1, by simp [standardEntry]⟩, ⟨1, -1, by simp [standardEntry]⟩,
        ⟨-1, 1, by simp [standardEntry]⟩, ⟨-1, -1, by simp [standardEntry]⟩]
    show f (fromEntries u _) = equiv u (fromEntries u _)
    rw [h, fromEntries_standardEntry, hf, equiv_arc]
  refine AlgHom.ext fun x => ?_
  have := DFunLike.congr_fun key ((ofCoordinates u).symm x)
  simpa using this

/-- **Parallel arcs.**  The isomorphism takes the element of `n` parallel arcs, listed from the
bottom, with the signs `η` on the left edge and `μ` on the right edge and heights increasing upwards
on both edges, to the official one. -/
theorem equiv_parallelArcs {n : ℕ} (η μ : Fin n → ℤˣ) :
    equiv u (parallelArcs u η μ) = _root_.Skein.Bigon.arcs R u η μ := by
  induction n with
  | zero =>
    rw [parallelArcs_zero, map_one, _root_.Skein.Bigon.arcs, _root_.Skein.Bigon.arcs_zero]
    exact StatedSkein.one_def _ R u
  | succ n ih =>
    conv_lhs => rw [← Fin.snoc_init_self η, ← Fin.snoc_init_self μ]
    rw [parallelArcs_snoc, map_mul, equiv_arc, ih]
    exact (_root_.Skein.Bigon.mk_arcs_one_succ R u η μ).symm

/-- **The canonical basis.**  The isomorphism of the two stated skein algebras of the bigon that
takes single arcs to single arcs takes the canonical basis of Costantino and Lê to the official
canonical basis. -/
theorem image_canonicalBasis :
    equiv u '' canonicalBasis u = _root_.Skein.Bigon.canonicalBasis R u := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, η, μ, hη, hμ, rfl⟩, rfl⟩
    rw [equiv_parallelArcs]
    exact _root_.Skein.Bigon.mk_arcs_one_mem_canonicalBasis R u hη hμ
  · intro hx
    obtain ⟨n, η, μ, hη, hμ, rfl⟩ := _root_.Skein.Bigon.exists_of_mem_canonicalBasis R u hx
    exact ⟨_, ⟨n, η, μ, hη, hμ, rfl⟩, equiv_parallelArcs u η μ⟩

end Published3.Links.BigonAlgebra
