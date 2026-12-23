import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeLifting
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.AdaptedReductions

/-!
# Reductions of modifications of versal bundles

Let a versal bundle be modified at a point of the curve, and let the source of the modification have
a reduction to a subgroup.  Then the bundle has a reduction such that all its deformations, with the
point, come from modifications of the same class whose sources have reductions that deform the given
one.

## Main results

* `SatakeTheory.HeckeSlices.FramedPoint.IsVersal.exists_reduction`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement SatakeTheory.CoarseFunctor
  DerivedGeometry DerivedGeometry.ClassicalPrestack
open HopfAlgebra SatakeTheory.OneLabel SatakeTheory.OpenWindow
open LanglandsSpectral (TorsorMapAlong)
open scoped MonObj

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
  [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k H'] [Algebra.Smooth k H']
  {B : ClassicalPrestack k} {F : B.toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory}
  {c : FramedPoint hV hs F} {r : MatrixRealisation k H} {N : ℕ}

/-- **Deformations of a reduction of a versal bundle come from modifications** whose sources have
reductions that deform a given one. -/
theorem FramedPoint.IsVersal.exists_reduction (hc : c.IsVersal (2 * N)) {b : B.obj}
    (m : c.point ⟶ b) {M : Modification (BunPoint.algebra (F.obj b)) (oneTuple c.position)
      (BunPoint.torsor (F.obj c.point))} (hm : (BunPoint.Hom.map (F.map m)).hom = M.map)
    (hM : IsLoopClass r N (modificationClass c.frame M))
    {Z : SchemeTorsor (hopfGroup k H') (X ⊗ specOver (BunPoint.algebra (F.obj b)))}
    (z : TorsorMapAlong π Z M.source)
    {ρ : discOver k (BunPoint.algebra (F.obj b)) ⟶ Z.tot}
    (hρ : ρ ≫ Z.proj = seriesDisc hV hs (le_preimage_paramTuple c.le_preimage M.map))
    (hπ : ∀ g : puncturedDiscOver k (BunPoint.algebra (F.obj b)) ⟶ hopfGroup k H,
      ∃ (b' : puncturedDiscOver k (BunPoint.algebra (F.obj b)) ⟶ hopfGroup k H')
        (a : discOver k (BunPoint.algebra (F.obj b)) ⟶ hopfGroup k H),
        g * (b' ≫ algHomEquivSpec (π : H →ₐ[k] H')) =
          puncturedDiscInclusion k (BunPoint.algebra (F.obj b)) ≫ a) :
    ∃ (Z' : SchemeTorsor (hopfGroup k H') (X ⊗ specOver (BunPoint.algebra (F.obj b))))
      (z' : TorsorMapAlong π Z' (BunPoint.torsor (F.obj b))),
      ∀ ⦃t : B.obj⦄ (p : t ⟶ b) (_ : IsThickening (B.p.map p))
        ⦃i : BunPoint.algebra (F.obj b) ⟶ BunPoint.algebra (F.obj t)⦄
        (_ : i ≫ BunPoint.Hom.map (F.map p) = 𝟙 _)
        ⦃y : specOver (BunPoint.algebra (F.obj t)) ⟶ X⦄ (_ : ⊤ ≤ y.left ⁻¹ᵁ V)
        (_ : algHomEquivSpec (BunPoint.Hom.map (F.map p)).hom ≫ y =
          algHomEquivSpec (BunPoint.Hom.map (F.map m)).hom ≫ c.position)
        ⦃W' : SchemeTorsor (hopfGroup k H') (X ⊗ specOver (BunPoint.algebra (F.obj t)))⦄
        (w' : TorsorMapAlong π W' (BunPoint.torsor (F.obj t)))
        (v' : MapOver (X ◁ algHomEquivSpec (BunPoint.Hom.map (F.map p)).hom) Z' W')
        (_ : z'.hom ≫ (BunPoint.Hom.torsor (F.map p)).hom = v'.hom ≫ w'.hom),
        ∃ (f : c.point ⟶ t) (M' : Modification (BunPoint.algebra (F.obj t)) (oneTuple c.position)
            (BunPoint.torsor (F.obj c.point))) (_ : (BunPoint.Hom.map (F.map f)).hom = M'.map)
          (hp : (BunPoint.Hom.map (F.map p)).hom.comp M'.map = M.map)
          (n : MapOver (X ◁ algHomEquivSpec (BunPoint.Hom.map (F.map p)).hom) M.source M'.source),
          f ≫ p = m ∧ algHomEquivSpec M'.map ≫ c.position = y ∧
            (torsorGrassmannian (hopfGroup k H)).map i (modificationClass c.frame M) =
              modificationClass c.frame M' ∧
            M.off.hom ≫ n.hom = (offMap (oneTuple c.position) _ hp).hom ≫ M'.off.hom ∧
            ∃ (W : SchemeTorsor (hopfGroup k H') (X ⊗ specOver (BunPoint.algebra (F.obj t))))
              (w : TorsorMapAlong π W M'.source)
              (v : MapOver (X ◁ algHomEquivSpec (BunPoint.Hom.map (F.map p)).hom) Z W),
              z.hom ≫ n.hom = v.hom ≫ w.hom := by
  obtain ⟨e, he⟩ : ∃ e : MapOver (X ◁ algHomEquivSpec M.map) (BunPoint.torsor (F.obj b))
      (BunPoint.torsor (F.obj c.point)), e.hom = (BunPoint.Hom.torsor (F.map m)).hom := by
    rw [← hm]
    exact ⟨_, rfl⟩
  obtain ⟨Z', z', h⟩ := exists_moved_reduction c.frame hM z hρ hπ e
  refine ⟨Z', z', fun t p hp i hi y hy hpy W' w' v' hv' ↦ ?_⟩
  have hp' := (isThickening_map_iff F p).2 hp
  obtain ⟨τ, ⟨τ₀, hτ₀, hτ⟩, h⟩ := h hp'.1 hp'.2 hi hy (hpy.trans (by rw [hm])) _ w' v' hv'
  let T₀ : FramedPoint hV hs F := ⟨b, _, le_preimage_paramTuple c.le_preimage M.map, τ₀⟩
  let T : FramedPoint hV hs F := ⟨t, y, hy, τ⟩
  obtain ⟨f, hf⟩ := hc (t := T) (t₀ := T₀) ⟨p, hpy.trans (by rw [hm]),
    congrArg (_ ≫ ·) hτ.symm⟩ hp.1 hp.2 ⟨m, by rw [hm], congrArg (_ ≫ ·)
      ((congrArg (τ₀.hom ≫ ·) he.symm).trans (hτ₀.trans (by rw [← hm]; rfl)))⟩
  have hfm : (BunPoint.Hom.map (F.map p)).hom.comp (BunPoint.Hom.map (F.map f.hom)).hom = M.map :=
    (congrArg (fun q => (BunPoint.Hom.map q).hom) ((F.map_comp f.hom p).symm.trans
      (congrArg F.map hf))).trans hm
  obtain ⟨g, hg, hgM⟩ := hM
  obtain ⟨M', hM', hcM⟩ := exists_modificationClass_eq c.frame (BunPoint.Hom.map (F.map f.hom)).hom
    (pointsMap k H (LaurentSeries.mapCoeffAlgHom i.hom) g)
  have h₁ : (torsorGrassmannian (hopfGroup k H)).map i (modificationClass c.frame M) =
      modificationClass c.frame M' := by
    rw [hcM, ← hgM, OneLabel.map_loopTorsorClass]
  have h₂ : (torsorGrassmannian (hopfGroup k H)).map (BunPoint.Hom.map (F.map p))
      (modificationClass c.frame M') = modificationClass c.frame M := by
    rw [← h₁, ← Functor.map_comp_apply, hi, Functor.map_id_apply]
  have hpM : (BunPoint.Hom.map (F.map p)).hom.comp M'.map = M.map := by rw [hM', hfm]
  obtain ⟨_, n, hn⟩ := isPush_of_map_modificationClass c.frame (BunPoint.Hom.map (F.map p)) hpM h₂
  obtain ⟨e', he'⟩ : ∃ e' : MapOver (X ◁ algHomEquivSpec M'.map) (BunPoint.torsor (F.obj t))
      (BunPoint.torsor (F.obj c.point)), e'.hom = (BunPoint.Hom.torsor (F.map f.hom)).hom := by
    rw [hM']
    exact ⟨_, rfl⟩
  have hy' : algHomEquivSpec M'.map ≫ c.position = y := by
    rw [hM']
    exact f.position_comp
  refine ⟨f.hom, M', hM'.symm, hpM, n, hf, hy', h₁, hn, h hy' e' ?_ ?_ hpM h₁ n hn⟩
  · rw [he', he]
    exact congrArg (fun q => (BunPoint.Hom.torsor q).hom) ((F.map_comp f.hom p).symm.trans
      (congrArg F.map hf))
  · rw [he', hM']
    exact f.frame_comp

end SatakeTheory.HeckeSlices

end
