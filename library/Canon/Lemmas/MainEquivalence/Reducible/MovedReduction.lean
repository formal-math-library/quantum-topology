import Canon.Lemmas.MainEquivalence.Lines.MovedDegree
import Canon.Lemmas.MainEquivalence.Reducible.BorelDegree
import Canon.Lemmas.MainEquivalence.Uniformisation.GlueingAlong

/-!
# Loops in a subgroup move a bundle and its reduction

Let a bundle on a curve have a frame on the disc at a point that comes from a reduction to a
subgroup.  A loop in the subgroup then moves the bundle and the reduction together.  The degrees of
a bundle for a torus that the reduction induces go down by the orders of the loop.

## Main results

* `SatakeTheory.MainEquivalence.exists_moved_along`: moved bundles along a homomorphism.
* `SatakeTheory.MainEquivalence.exists_moved_degrees`: the degrees of the moved reduction.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard LanglandsSpectral HopfAlgebra
open AlgebraicGeometry.SchemeTorsor
open _root_.MainEquivalence (exists_lift_of_mapOver hasFibreDegree_of_mapOver)

namespace SatakeTheory.MainEquivalence

section Along

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H L : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L] {β : hopfGroup k L ⟶ hopfGroup k H}
  {C : DiscCover X} {R A : CommAlgCat.{u} k}
  {B : SchemeTorsor (hopfGroup k L) (X ⊗ (algSpec (.of k)).obj (op R))}
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op R))}
  {j : B.tot ⟶ E.tot} (hj : j ≫ E.proj = B.proj)
  (hj' : B.act ≫ j = lift (fst _ _ ≫ j) (snd _ _ ≫ β) ≫ E.act)
  {s : C.disc.obj (op R) ⟶ B.tot} (hs : s ≫ B.proj = C.discMap.app (op R))
  {r : C.disc.obj (op R) ⟶ E.tot} (hr : r ≫ E.proj = C.discMap.app (op R)) (h : s ≫ j = r)

include hj hj' h

/-- A map of bundles along a homomorphism gives one off the point, over every algebra. -/
theorem exists_offPoint_along (φ : R ⟶ A) :
    ∃ u : ((OffPoint.ofFrame ⟨R, B⟩ s hs).push φ).torsor.tot ⟶
        ((OffPoint.ofFrame ⟨R, E⟩ r hr).push φ).torsor.tot,
      u ≫ ((OffPoint.ofFrame ⟨R, E⟩ r hr).push φ).torsor.proj =
          ((OffPoint.ofFrame ⟨R, B⟩ s hs).push φ).torsor.proj ∧
        ((OffPoint.ofFrame ⟨R, B⟩ s hs).push φ).torsor.act ≫ u =
          lift (fst _ _ ≫ u) (snd _ _ ≫ β) ≫ ((OffPoint.ofFrame ⟨R, E⟩ r hr).push φ).torsor.act ∧
        ((OffPoint.ofFrame ⟨R, B⟩ s hs).push φ).point ≫ u =
          ((OffPoint.ofFrame ⟨R, E⟩ r hr).push φ).point := by
  let m := (OffPoint.ofFrame (C := C) ⟨R, E⟩ r hr).toPush φ
  let n := (OffPoint.ofFrame (C := C) ⟨R, B⟩ s hs).toPush φ
  let m' : MapOver (C.offMap.app (op R)) _ E := .ofPullback _ _
  let n' : MapOver (C.offMap.app (op R)) _ B := .ofPullback _ _
  have hm : (OffPoint.ofFrame (C := C) ⟨R, E⟩ r hr).point ≫ m'.hom = C.toDisc.app (op R) ≫ r :=
    (Glueing.ofFrame (C := C) ⟨R, E⟩ r hr).comm
  have hn : (OffPoint.ofFrame (C := C) ⟨R, B⟩ s hs).point ≫ n'.hom = C.toDisc.app (op R) ≫ s :=
    (Glueing.ofFrame (C := C) ⟨R, B⟩ s hs).comm
  obtain ⟨u, h₁, h₂, h₃⟩ := exists_lift_of_mapOver (m.torsor.comp m') (n.torsor.comp n') hj hj'
  refine ⟨u, h₂, h₃, (m.torsor.comp m').isPullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, h₁]
    change _ ≫ (n.torsor.hom ≫ n'.hom) ≫ j = _ ≫ m.torsor.hom ≫ m'.hom
    rw [Category.assoc, reassoc_of% n.point, reassoc_of% m.point, reassoc_of% hn, hm, h]
    rfl
  · rw [Category.assoc, h₂, OffPoint.point_proj, OffPoint.point_proj]

/-- **Loops of a subgroup** move a bundle and its reduction to the subgroup together. -/
theorem exists_moved_along [Algebra.FiniteType k H] [IsMonHom β] (φ : R ⟶ A)
    {l : C.meet.obj (op A) ⟶ hopfGroup k L} {l' : C.meet.obj (op A) ⟶ hopfGroup k H}
    (hl : l ≫ β = l') (Y : Glueing (((OffPoint.ofFrame ⟨R, B⟩ s hs).push φ).move l))
    (Y' : Glueing (((OffPoint.ofFrame ⟨R, E⟩ r hr).push φ).move l')) :
    ∃ v : Y.torsor.tot ⟶ Y'.torsor.tot, v ≫ Y'.torsor.proj = Y.torsor.proj ∧
      Y.torsor.act ≫ v = lift (fst _ _ ≫ v) (snd _ _ ≫ β) ≫ Y'.torsor.act := by
  obtain ⟨u, hu, hu', h'⟩ := exists_offPoint_along hj hj' hs hr h φ
  refine exists_glueing_along Y hu hu'
    (((OffPoint.ofFrame ⟨R, E⟩ r hr).push φ).move l').point_proj ?_ Y'
  rw [Category.assoc, hu', comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, h', hl]

end Along

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) {Λ : Type u}
  [AddCommGroup Λ] [Module.Finite ℤ Λ] [Algebra.FiniteType k (AddMonoidAlgebra k Λ)]

/-- The degree of a line changed by a loop over another algebra. -/
theorem hasFibreDegree_push_move {Q : OffPoint _ (pointCover ht)}
    (Z : Glueing (H := AddMonoidAlgebra k Λ) Q) {A : CommAlgCat.{u} k} (φ : Q.algebra ⟶ A)
    {γ : LoopGroup k (AddMonoidAlgebra k Λ) A} {χ : Λ} {n : ℤ}
    (hγ : γ.val.ofConv (AddMonoidAlgebra.single χ 1) = HahnSeries.single n 1) {d : ℤ}
    (h : HasFibreDegree (Z.torsor.associatedBundle (FDComod.character k χ)) d)
    (Y : Glueing ((Q.push φ).move (loopSection k (AddMonoidAlgebra k Λ) A γ))) :
    HasFibreDegree (Y.torsor.associatedBundle (FDComod.character k χ)) (d - n) := by
  obtain ⟨Y₀⟩ := Glueing.nonempty (Q.push φ)
  exact hasFibreDegree_move ht Y₀ hγ Y
    (hasFibreDegree_of_mapOver (Z.hom Y₀ (Q.toPush φ)).torsor h)

/-- **The degrees of a moved reduction**: a loop of a subgroup moves a bundle, its reduction and the
bundle for a torus that the reduction induces, whose degrees go down by the orders of the loop. -/
theorem exists_moved_degrees {H L : Type u} [CommRing H] [HopfAlgebra k H] [CommRing L]
    [HopfAlgebra k L] [Algebra.FiniteType k H] [Algebra.FiniteType k L]
    {β : hopfGroup k L ⟶ hopfGroup k H} [IsMonHom β] (ρ : AddMonoidAlgebra k Λ →ₐc[k] L)
    {R A : CommAlgCat.{u} k} {E : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op R))}
    {B : SchemeTorsor (hopfGroup k L) (X ⊗ (algSpec (.of k)).obj (op R))}
    {F : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k Λ)) (X ⊗ (algSpec (.of k)).obj (op R))}
    {j : B.tot ⟶ E.tot} (hj : j ≫ E.proj = B.proj)
    (hj' : B.act ≫ j = lift (fst _ _ ≫ j) (snd _ _ ≫ β) ≫ E.act)
    {q : B.tot ⟶ F.tot} (hq : q ≫ F.proj = B.proj)
    (hq' : B.act ≫ q = lift (fst _ _ ≫ q) (snd _ _ ≫
      algHomEquivSpec (ρ : AddMonoidAlgebra k Λ →ₐ[k] L)) ≫ F.act)
    {d : Λ →+ ℤ} (hF : ∀ χ, HasFibreDegree (F.associatedBundle (FDComod.character k χ)) (d χ))
    {s : (pointCover ht).disc.obj (op R) ⟶ B.tot} {r : (pointCover ht).disc.obj (op R) ⟶ E.tot}
    (hr : r ≫ E.proj = (pointCover ht).discMap.app (op R)) (hs : s ≫ j = r) (φ : R ⟶ A)
    {γ : LoopGroup k L A} {ν : Λ →+ ℤ}
    (hν : ∀ χ, γ.val.ofConv (ρ (AddMonoidAlgebra.single χ 1)) = HahnSeries.single (ν χ) 1)
    (Y : Glueing (((OffPoint.ofFrame (C := pointCover ht) ⟨R, E⟩ r hr).push φ).move
      (loopSection k L A γ ≫ β))) :
    ∃ (B' : SchemeTorsor (hopfGroup k L) (X ⊗ (algSpec (.of k)).obj (op A)))
      (F' : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k Λ)) (X ⊗ (algSpec (.of k)).obj (op A)))
      (w : B'.tot ⟶ Y.torsor.tot) (v : B'.tot ⟶ F'.tot),
      (w ≫ Y.torsor.proj = B'.proj ∧
        B'.act ≫ w = lift (fst _ _ ≫ w) (snd _ _ ≫ β) ≫ Y.torsor.act) ∧
      (v ≫ F'.proj = B'.proj ∧ B'.act ≫ v = lift (fst _ _ ≫ v) (snd _ _ ≫
        algHomEquivSpec (ρ : AddMonoidAlgebra k Λ →ₐ[k] L)) ≫ F'.act) ∧
      ∀ χ, HasFibreDegree (F'.associatedBundle (FDComod.character k χ)) ((d - ν) χ) := by
  have := BorelTorus.isMonHom_algHomEquivSpec ρ
  have hsB : s ≫ B.proj = (pointCover ht).discMap.app (op R) := by rw [← hj, reassoc_of% hs, hr]
  have hsF : (s ≫ q) ≫ F.proj = (pointCover ht).discMap.app (op R) := by
    rw [Category.assoc, hq, hsB]
  let γ' : LoopGroup k (AddMonoidAlgebra k Λ) A := Points.ofAlgHom k _
    (γ.val.ofConv.comp (ρ : AddMonoidAlgebra k Λ →ₐ[k] L))
  have e : loopSection k L A γ ≫ algHomEquivSpec (ρ : AddMonoidAlgebra k Λ →ₐ[k] L) =
      loopSection k (AddMonoidAlgebra k Λ) A γ' := (algHomEquivSpec_comp _ _).symm
  obtain ⟨Y₁⟩ := Glueing.nonempty (((OffPoint.ofFrame (C := pointCover ht) ⟨R, B⟩ s hsB).push
    φ).move (loopSection k L A γ))
  obtain ⟨Y₂⟩ := Glueing.nonempty (((OffPoint.ofFrame (C := pointCover ht) ⟨R, F⟩ (s ≫ q)
    hsF).push φ).move (loopSection k (AddMonoidAlgebra k Λ) A γ'))
  obtain ⟨w, hw⟩ := exists_moved_along (C := pointCover ht) hj hj' hsB hr hs φ rfl Y₁ Y
  obtain ⟨v, hv⟩ := exists_moved_along (C := pointCover ht) hq hq' hsB hsF rfl φ e Y₁ Y₂
  exact ⟨Y₁.torsor, Y₂.torsor, w, v, hw, hv, fun χ => hasFibreDegree_push_move ht
    (Glueing.ofFrame (C := pointCover ht) ⟨R, F⟩ (s ≫ q) hsF) φ (γ := γ') (hν χ) (hF χ) Y₂⟩

end SatakeTheory.MainEquivalence

end
