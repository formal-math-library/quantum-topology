/-
The sign of a homeomorphism on the pairing of one class, read along given paths.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.SignClasses
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PathLoops
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceClasses

/-!
# The sign on a class along paths

A homeomorphism of banded lists with a sign multiplies the pairing of a class of the sides by the
sign, the homomorphisms being compared in the banded spaces: at the label of the image class
instead of the image of the label, along a path on the sides.

## Main results

* `LowDimensionalTopology.pathHom_trans_map`, `LowDimensionalTopology.pathHom_cast_map`.
* `LowDimensionalTopology.DiscDatum.cupPairing_colour_of_hasSign`.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Manifold3 (tetrahedraSpace IsTetrahedronList IsTopologicalHaken)
open NormalSurfaces (tetraList)
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace LowDimensionalTopology

section PathHom

variable {Z W M : Type} [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace M] {x₀ : M}

/-- Loops moved along a path read alike along the lengthened path. -/
theorem pathHom_trans_map (f : C(Z, M)) {z w : Z} (γ : Path x₀ (f z)) (ε : Path z w)
    (p : FundamentalGroup Z z) :
    pathHom f w (γ.trans (ε.map f.continuous)) (pathHom (ContinuousMap.id Z) z ε.symm p) =
      pathHom f z γ p := by
  induction p using Path.Homotopic.Quotient.ind with | mk l => ?_
  erw [pathHom_mk, pathHom_mk]
  refine congrArg FundamentalGroup.fromPath ?_
  show qmk ((γ.trans (ε.map f.continuous)).trans
    (((ε.symm.trans (l.trans ε.symm.symm)).map f.continuous).trans
      (γ.trans (ε.map f.continuous)).symm)) = qmk (γ.trans ((l.map f.continuous).trans γ.symm))
  simp only [Path.map_trans, ← Path.map_symm, Path.trans_symm, Path.symm_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  have h1 : ∀ {a b c : M} (u : Path.Homotopic.Quotient a b) (v : Path.Homotopic.Quotient a c),
      u.trans (u.symm.trans v) = v := fun u v => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  rw [h1, h1]

/-- Loops read through a map that factors. -/
theorem pathHom_cast_map {f : C(W, M)} {g : C(Z, M)} {k : C(Z, W)} (h : ∀ z, f (k z) = g z)
    {z : Z} (γ : Path x₀ (g z)) (p : FundamentalGroup Z z) :
    pathHom f (k z) (γ.cast rfl (h z)) (FundamentalGroup.map k z p) = pathHom g z γ p := by
  obtain rfl : f.comp k = g := ContinuousMap.ext h
  induction p using Path.Homotopic.Quotient.ind with | mk l => ?_
  show pathHom f (k z) γ (FundamentalGroup.fromPath (qmk (l.map k.continuous))) =
    pathHom (f.comp k) z γ (FundamentalGroup.fromPath (qmk l))
  rw [pathHom_mk, pathHom_mk]
  rfl

/-- The loops closed up along lengthened paths, moved back. -/
theorem pathHom_closedUp {z w a b : Z} (ε : Path z w) (q : ∀ a, Path w a) (s : Path a b) :
    pathHom (ContinuousMap.id Z) z ε.symm (Goldman.closedUp (fun a => ε.trans (q a)) s) =
      Goldman.closedUp q s := by
  show pathHom (ContinuousMap.id Z) z ε.symm
      (FundamentalGroup.fromPath (qmk ((ε.trans (q a)).trans (s.trans (ε.trans (q b)).symm)))) = _
  erw [pathHom_mk]
  refine congrArg FundamentalGroup.fromPath ?_
  show qmk (ε.symm.trans (((ε.trans (q a)).trans (s.trans (ε.trans (q b)).symm)).trans
    ε.symm.symm)) = qmk ((q a).trans (s.trans (q b).symm))
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc (qmk ε).symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

end PathHom

namespace DiscDatum

variable {D E : DiscDatum}

/-- **A homeomorphism with a sign multiplies the pairing of a class by the sign**, read at the
label of the image along a path on the sides. -/
theorem cupPairing_colour_of_hasSign (hs : isSigned (bandedList D) D.2.2.1 = true)
    (hX : IsTopologicalHaken (tetrahedraSpace (bandedList D)))
    (hs' : isSigned (bandedList E) E.2.2.1 = true)
    (hY : IsTopologicalHaken (tetrahedraSpace (bandedList E)))
    (H : (bandedInput D).space ≃ₜ (bandedInput E).space) {e : Bool}
    (he : HasSign (bandedInput D) (bandedInput E) H e) {v v' : ℕ}
    (hv : SameMember (bandedInput D).sides v v) (hv' : SameMember (bandedInput E).sides v' v')
    (q : ∀ p, Path ((bandedInput D).classVertex hv) p)
    (q' : ∀ p, Path ((bandedInput E).classVertex hv') p) {x₀ : (bandedInput D).space}
    (γ : Path x₀ ((bandedInput D).classToSpace v ((bandedInput D).classVertex hv)))
    (δ : Path (H ((bandedInput D).classToSpace v ((bandedInput D).classVertex hv)))
      ((bandedInput E).classToSpace v' ((bandedInput E).classVertex hv')))
    (hδ : ∀ t, (δ t).1 ∈ tetrahedraSpace (bandedInput E).sides)
    {cH eH : FundamentalGroup _ ((bandedInput D).classVertex hv) →* Multiplicative ℤ}
    {c c' : FundamentalGroup _ ((bandedInput E).classVertex hv') →* Multiplicative ℤ}
    (hcH : ∀ p p', FundamentalGroup.map (H : C((bandedInput D).space, (bandedInput E).space)) x₀
        (pathHom ((bandedInput D).classToSpace v) _ γ p) =
      pathHom ((bandedInput E).classToSpace v') _ ((γ.map H.continuous).trans δ) p' →
        cH p = c p')
    (heH : ∀ p p', FundamentalGroup.map (H : C((bandedInput D).space, (bandedInput E).space)) x₀
        (pathHom ((bandedInput D).classToSpace v) _ γ p) =
      pathHom ((bandedInput E).classToSpace v') _ ((γ.map H.continuous).trans δ) p' →
        eH p = c' p') :
    cupPairing (tetraList (bandedList D)) D.2.2.1 (sideList (bandedList D)) (classLabel q) cH eH =
      signOf e * cupPairing (tetraList (bandedList E)) E.2.2.1 (sideList (bandedList E))
        (classLabel q') c c' := by
  classical
  simp only [isSigned, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hs hs'
  have hS : IsSignedSurface (bandedInput D).1.1 (tetraList (bandedInput D).1)
      (bandedInput D).2.1 (sideList (bandedInput D).1) :=
    isSignedSurface_sideList hX.2.2.1 hs.1 hs.2
  have hS' : IsSignedSurface (bandedInput E).1.1 (tetraList (bandedInput E).1)
      (bandedInput E).2.1 (sideList (bandedInput E).1) :=
    isSignedSurface_sideList hY.2.2.1 hs'.1 hs'.2
  obtain ⟨g, hg⟩ := exists_sideHomeomorph hX.2.2.1 hY.2.2.1 H
  -- the path on the sides joins the two labels
  let δs : Path (g (classInclusion _ _ v ((bandedInput D).classVertex hv)))
      (classInclusion _ _ v' ((bandedInput E).classVertex hv')) :=
    { toFun := fun t => ⟨(δ t).1, hδ t⟩
      continuous_toFun := (continuous_subtype_val.comp δ.continuous).subtype_mk _
      source' := Subtype.ext ((congrArg Subtype.val δ.source).trans
        (hg (classInclusion _ _ v ((bandedInput D).classVertex hv))
          ((bandedInput D).classToSpace v ((bandedInput D).classVertex hv)) rfl))
      target' := Subtype.ext (congrArg Subtype.val δ.target :) }
  have hlab : classInclusion (bandedInput D).1.1 (sideList (bandedInput D).1) v
      ((bandedInput D).classVertex hv) =
      labelVertex hv := rfl
  have hlab' : classInclusion (bandedInput E).1.1 (sideList (bandedInput E).1) v'
      ((bandedInput E).classVertex hv') = labelVertex hv' := rfl
  obtain ⟨k, hk⟩ := exists_classHomeomorph hS hS' g hv hv' ⟨(δs.cast (by rw [hlab])
    hlab'.symm).symm⟩
  -- the same path inside the class
  have hin : ∀ t, (δs t).1 ∈
      classSpace (bandedInput E).1.1 (sideList (bandedInput E).1) v' := fun t => by
    refine (mem_classSpace_iff hS' hv' _).2 ?_
    have h : Joined (classInclusion _ _ v' ((bandedInput E).classVertex hv')) (δs t) :=
      Joined.trans ⟨δs.symm⟩ ⟨(δs.subpath 0 t).cast δs.source.symm rfl⟩
    exact hlab' ▸ h
  let ε : Path (k ((bandedInput D).classVertex hv)) ((bandedInput E).classVertex hv') :=
    { toFun := fun t => ⟨(δs t).1, hin t⟩
      continuous_toFun := (continuous_subtype_val.comp δs.continuous).subtype_mk _
      source' := Subtype.ext ((congrArg Subtype.val δs.source).trans
        (congrArg Subtype.val (hk ((bandedInput D).classVertex hv))).symm)
      target' := Subtype.ext (congrArg Subtype.val δs.target :) }
  have hfac : ∀ p, (bandedInput E).classToSpace v' (k p) =
      H ((bandedInput D).classToSpace v p) := fun p => Subtype.ext
    ((congrArg Subtype.val (hk p)).trans
      (hg (classInclusion _ _ v p) ((bandedInput D).classToSpace v p) rfl).symm)
  -- the values at the image of the label
  have key : ∀ (a : FundamentalGroup _ ((bandedInput D).classVertex hv) →* Multiplicative ℤ)
      (a' : FundamentalGroup _ ((bandedInput E).classVertex hv') →* Multiplicative ℤ),
      (∀ p p', FundamentalGroup.map (H : C((bandedInput D).space, (bandedInput E).space)) x₀
          (pathHom ((bandedInput D).classToSpace v) _ γ p) =
        pathHom ((bandedInput E).classToSpace v') _ ((γ.map H.continuous).trans δ) p' →
          a p = a' p') →
      a = (a'.comp (pathHom (ContinuousMap.id _) (k ((bandedInput D).classVertex hv)) ε.symm)).comp
        (FundamentalGroup.map (k : C(classSpace (bandedInput D).1.1 (sideList (bandedInput D).1) v,
          classSpace (bandedInput E).1.1 (sideList (bandedInput E).1) v'))
        ((bandedInput D).classVertex hv)) :=
    fun a a' ha => MonoidHom.ext fun p => ha p _ (by
      rw [map_pathHom]
      refine (pathHom_cast_map (f := (bandedInput E).classToSpace v')
        (k := (k : C(classSpace (bandedInput D).1.1 (sideList (bandedInput D).1) v,
          classSpace (bandedInput E).1.1 (sideList (bandedInput E).1) v'))) hfac _ _).symm.trans ?_
      refine (pathHom_trans_map ((bandedInput E).classToSpace v') _ ε _).symm.trans ?_
      refine congrArg (fun η => pathHom ((bandedInput E).classToSpace v') _ η _) ?_
      refine Path.ext (funext fun t => Subtype.ext ?_)
      simp only [Path.trans_apply]
      split_ifs <;> rfl)
  have hq'' : ∀ x y, pathHom (ContinuousMap.id _) (k ((bandedInput D).classVertex hv)) ε.symm
      (classLabel (fun a => ε.trans (q' a)) x y) = classLabel q' x y := fun x y => by
    simp only [classLabel]
    split_ifs
    · rw [map_inv, pathHom_closedUp]
    · rw [map_one]
  have hmain := (hasSign_iff_forall_class hS hS' H g hg e).1 he v v' hv hv' k hk
    ((bandedInput D).classVertex hv) q
    (fun a => ε.trans (q' a))
    (c.comp (pathHom (ContinuousMap.id _) (k ((bandedInput D).classVertex hv)) ε.symm))
    (c'.comp (pathHom (ContinuousMap.id _) (k ((bandedInput D).classVertex hv)) ε.symm))
  rw [key cH c hcH, key eH c' heH]
  refine hmain.trans (congrArg (signOf e * ·) ?_)
  simp only [cupPairing_eq_pairing, MonoidHom.comp_apply, hq'']

end DiscDatum

end LowDimensionalTopology
