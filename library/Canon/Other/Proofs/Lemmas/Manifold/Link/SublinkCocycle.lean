import Canon.Other.Proofs.Lemmas.Manifold.Link.LinkingCocycle

/-!
# Linking cocycles and sublinks

The complement of a link lies in that of each sublink. The linking cocycle of a component of the
sublink agrees there with that of the same component of the link on loops, and up to the
difference of a potential at the ends on paths.

## Main results

* `Canon.Link.linkingCocycle_loop_sublink`
* `Canon.Link.exists_potential_linkingCocycle_sublink`
-/

noncomputable section

open Set
open scoped unitInterval

namespace Canon.Link

variable {L L' : Link} (ι : Fin L.numComponents → Fin L'.numComponents)

/-- A sublink has the smaller image. -/
theorem sphereImage_subset_of_curve_eq (hι : ∀ i, L'.curve (ι i) = L.curve i) :
    L.sphereImage ⊆ L'.sphereImage :=
  image_mono (iUnion_subset fun i => (hι i).symm ▸ subset_iUnion_of_subset (ι i) subset_rfl)

variable (hι : ∀ i, L'.curve (ι i) = L.curve i)

/-- The complement of a link in that of its sublink. -/
def sublinkInclusion : C(↥(L'.sphereImage)ᶜ, ↥(L.sphereImage)ᶜ) :=
  ⟨inclusion (compl_subset_compl.2 (sphereImage_subset_of_curve_eq ι hι)),
    continuous_inclusion _⟩

/-- On a loop the cocycle of a component of a sublink is that of the component of the link. -/
theorem linkingCocycle_loop_sublink (i : Fin L.numComponents) {a : ↥(L'.sphereImage)ᶜ}
    (p : Path a a) :
    L'.linkingCocycle (ι i) (Hurewicz.pathSimplex p) =
      L.linkingCocycle i
        (Hurewicz.pathSimplex (p.map (sublinkInclusion ι hι).continuous)) := by
  have := L'.pathConnectedSpace_compl_sphereImage
  obtain ⟨x⟩ := L'.isPathConnected_complement.nonempty.to_subtype
  let c : Path (L'.complementMap x) a := PathConnectedSpace.somePath _ _
  let j := sublinkInclusion ι hι
  -- it is enough to treat loops at a point of space
  suffices h : ∀ l : Path (L'.complementMap x) (L'.complementMap x),
      L'.linkingCocycle (ι i) (Hurewicz.pathSimplex l) =
        L.linkingCocycle i (Hurewicz.pathSimplex (l.map j.continuous)) by
    have e := h ((c.trans p).trans c.symm)
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, linkingCocycle_trans,
      linkingCocycle_trans, linkingCocycle_trans, linkingCocycle_trans, linkingCocycle_symm,
      linkingCocycle_symm] at e
    linarith
  intro l
  obtain ⟨γ, hγ, q, hq, hql⟩ := L'.exists_contDiff_loop_class x
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
  have hh : (q.map L'.complementMap.continuous).Homotopic l :=
    Path.Homotopic.Quotient.eq.1 hql
  have hd : AreDisjointLoops γ (L.curve i) := hι i ▸ hγ (ι i)
  rw [← L'.linkingCocycle_homotopic (ι i) hh,
    ← L.linkingCocycle_homotopic i (hh.map j),
    L'.linkingCocycle_pathSimplex_eq_linkingNumber (ι i) _ (hγ (ι i))
      fun t => congrArg toSphereThree (hq t),
    L.linkingCocycle_pathSimplex_eq_linkingNumber i _ hd
      fun t => congrArg toSphereThree (hq t)]
  unfold Canon.linkingNumber
  rw [hι]

/-- On paths the cocycle of a component of a sublink differs from that of the component of the
link by a potential at the ends. -/
theorem exists_potential_linkingCocycle_sublink (i : Fin L.numComponents) :
    ∃ φ : ↥(L'.sphereImage)ᶜ → ℤ, ∀ {a b : ↥(L'.sphereImage)ᶜ} (p : Path a b),
      L'.linkingCocycle (ι i) (Hurewicz.pathSimplex p) =
        L.linkingCocycle i (Hurewicz.pathSimplex (p.map (sublinkInclusion ι hι).continuous)) +
          (φ b - φ a) := by
  have := L'.pathConnectedSpace_compl_sphereImage
  refine ⟨fun a => L'.linkingCocycle (ι i)
      (Hurewicz.pathSimplex (PathConnectedSpace.somePath L'.farPoint a)) -
    L.linkingCocycle i (Hurewicz.pathSimplex
      ((PathConnectedSpace.somePath L'.farPoint a).map (sublinkInclusion ι hι).continuous)),
    fun {a b} p => ?_⟩
  have e := linkingCocycle_loop_sublink ι hι i
    (((PathConnectedSpace.somePath L'.farPoint a).trans p).trans
      (PathConnectedSpace.somePath L'.farPoint b).symm)
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, linkingCocycle_trans, linkingCocycle_trans,
    linkingCocycle_trans, linkingCocycle_trans, linkingCocycle_symm, linkingCocycle_symm] at e
  linarith

end Canon.Link

end
