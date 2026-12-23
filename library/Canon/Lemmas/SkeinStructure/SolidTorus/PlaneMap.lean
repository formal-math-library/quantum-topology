/-
Moving links of the solid torus in the planes transverse to its core.
-/
import Canon.Homfly.FramedAnnulus
import Canon.Lemmas.Homfly.FramedSkein.AnnulusCommute
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# Maps of the planes transverse to the core

A smooth map `P` of the plane with a left inverse acts on the solid torus `(S¹ × ℝ) × ℝ` in the
planes transverse to the core, and carries a family of bands to a family of bands.

## Main results

* `SkeinStructure.isBandFamily_planeMap`: the image of a family of bands.
* `SkeinStructure.mk_append_planeMap_eq`: two links moved apart from one another keep the class.
* `SkeinStructure.mk_comp_planeMap_eq`: a link moved by a path of such maps keeps its class.
-/

noncomputable section

namespace SkeinStructure

open scoped Manifold ContDiff Topology
open Skein Function Set Homfly

/-- The map of the solid torus which is `P` in every plane transverse to the core. -/
def planeMap (P : ℝ × ℝ → ℝ × ℝ) (x : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  ((x.1.1, (P (x.1.2, x.2)).1), (P (x.1.2, x.2)).2)

/-- The plane of a point of the solid torus depends smoothly on it. -/
theorem contMDiff_plane :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun x : (Circle × ℝ) × ℝ => (x.1.2, x.2) :=
  (contMDiff_snd.comp contMDiff_fst).prodMk_space contMDiff_snd

/-- A smooth map of the plane gives a smooth map of the solid torus. -/
theorem contMDiff_planeMap {P : ℝ × ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (planeMap P) :=
  have h := hP.contMDiff.comp contMDiff_plane
  ((contMDiff_fst.comp contMDiff_fst).prodMk (contDiff_fst.contMDiff.comp h)).prodMk
    (contDiff_snd.contMDiff.comp h)

variable {n m : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
  {c : Fin m → ℝ × ℝ → (Circle × ℝ) × ℝ}

/-- A smooth map of the plane with a left inverse which is differentiable on the image carries
families of bands to families of bands. -/
theorem isBandFamily_planeMap (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    {P Q : ℝ × ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (hQ : LeftInverse Q P)
    (hdQ : ∀ q, DifferentiableAt ℝ Q (P q)) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i p => planeMap P (b i p) := by
  have hl : LeftInverse (planeMap Q) (planeMap P) := fun x => by
    simp [planeMap, hQ (x.1.2, x.2)]
  refine hb.comp_of_injOn (contMDiff_planeMap hP) hl.injective.injOn (fun x _ => ?_)
    fun x _ => BoundarylessManifold.isInteriorPoint
  have hpl := (contMDiff_plane.mdifferentiableAt (by simp) (x := planeMap P x))
  have hq : MDifferentiableAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun y : (Circle × ℝ) × ℝ => Q (y.1.2, y.2)) (planeMap P x) :=
    (hdQ (x.1.2, x.2)).mdifferentiableAt.comp (planeMap P x) hpl
  refine injective_mfderiv_of_leftInverse ((contMDiff_planeMap hP).mdifferentiableAt (by simp))
    ?_ hl
  exact ((mdifferentiableAt_fst.comp _ mdifferentiableAt_fst).prodMk
    (differentiable_fst.differentiableAt.mdifferentiableAt.comp _ hq)).prodMk
      (differentiable_snd.differentiableAt.mdifferentiableAt.comp _ hq)

/-- A smooth path of maps of the plane moves bands smoothly. -/
theorem contMDiff_planeMap_family (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    {P : ℝ → ℝ × ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => P q.1 q.2) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ × ℝ => planeMap (P p.1) (b i p.2) := by
  have hx := (hb.1 i).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff
  have h : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      fun p : ℝ × ℝ × ℝ => P p.1 ((b i p.2).1.2, (b i p.2).2) :=
    hP.contMDiff.comp (contDiff_fst.contMDiff.prodMk_space (contMDiff_plane.comp hx))
  exact ((contMDiff_fst.comp (contMDiff_fst.comp hx)).prodMk
    (contDiff_fst.contMDiff.comp h)).prodMk (contDiff_snd.contMDiff.comp h)

/-- Two families moved by paths of maps of the plane and disjoint at every time keep the class of
their union. -/
theorem mk_append_planeMap_eq (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (hc : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c)
    {P P' : ℝ → ℝ × ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => P q.1 q.2)
    (hP' : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => P' q.1 q.2)
    (hbP : ∀ u, IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun i p => planeMap (P u) (b i p))
    (hcP : ∀ u, IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun i p => planeMap (P' u) (c i p))
    (hd : ∀ u, ∀ x ∈ bandSet b, ∀ y ∈ bandSet c, planeMap (P u) x ≠ planeMap (P' u) y)
    {f₀ f₁ : Fin (n + m) → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (e0 : f₀ = Fin.append (fun i p => planeMap (P 0) (b i p)) fun i p => planeMap (P' 0) (c i p))
    (e1 : f₁ = Fin.append (fun i p => planeMap (P 1) (b i p)) fun i p => planeMap (P' 1) (c i p))
    (h0 : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) f₀)
    (h1 : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) f₁) :
    OrientedLinkClass.mk f₀ h0 = OrientedLinkClass.mk f₁ h1 :=
  Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u => Fin.append (fun i p => planeMap (P u) (b i p)) fun i p => planeMap (P' u) (c i p),
      Equiv.refl _, fun _ => 1,
      contMDiff_append_family (G := fun u i p => planeMap (P u) (b i p))
        (G' := fun u i p => planeMap (P' u) (c i p))
        (contMDiff_planeMap_family hb hP) (contMDiff_planeMap_family hc hP'),
      fun u _ => (hbP u).append (hcP u) (Set.disjoint_left.2 (by
        rintro _ ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', he⟩
        exact hd u _ ⟨i, s, t, ht, rfl⟩ _ ⟨j, s', t', ht', rfl⟩ he.symm)),
      fun _ => abs_one, e0.symm, fun i s t => by simp [e1]⟩)

/-- A family moved by a path of maps of the plane keeps its class. -/
theorem mk_comp_planeMap_eq (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    {P : ℝ → ℝ × ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => P q.1 q.2)
    (hbP : ∀ u, IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun i p => planeMap (P u) (b i p))
    {f₀ f₁ : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (e0 : f₀ = fun i p => planeMap (P 0) (b i p)) (e1 : f₁ = fun i p => planeMap (P 1) (b i p))
    (h0 : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) f₀)
    (h1 : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) f₁) :
    OrientedLinkClass.mk f₀ h0 = OrientedLinkClass.mk f₁ h1 :=
  Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u i p => planeMap (P u) (b i p), Equiv.refl _, fun _ => 1,
      contMDiff_planeMap_family hb hP, fun u _ => hbP u, fun _ => abs_one, e0.symm,
      fun i s t => by simp [e1]⟩)

end SkeinStructure
