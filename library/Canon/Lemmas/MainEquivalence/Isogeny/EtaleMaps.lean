import Canon.Lemmas.CategoryTheory.FourierMukai.Convolution
import Canon.Lemmas.MainEquivalence.Isogeny.EtaleLifts
import Canon.Lemmas.MainEquivalence.Isogeny.KernelScheme

/-!
# Maps of bundles and étale homomorphisms

Let `G → G'` be an étale homomorphism of affine groups. Then a torsor of `G` is étale over the
induced torsor of `G'`. So maps of torsors lift along nilpotent thickenings like the maps of the
induced torsors. This applies to isogenies.

## Main results

* `SatakeTheory.MainEquivalence.etale_toInducedAlong`
* `SatakeTheory.MainEquivalence.exists_lift_inducedMapOver`
* `SatakeTheory.MainEquivalence.exists_lift_isogeny`: **maps of bundles lift along thickenings** like
  the maps of the bundles induced along an isogeny.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard
  LanglandsStatement
open _root_.MainEquivalence (IsIsogeny)

namespace SatakeTheory.MainEquivalence

section Torsors

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] (π : G ⟶ G') [IsMonHom π]
  [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom] {Y : Over B}
  (P : SchemeTorsor G Y)

/-- The fibres of the map to an induced torsor. -/
theorem isPullback_act_toInducedAlong :
    IsPullback P.act (P.tot ◁ π) (toInducedAlong π P)
      (lift (fst _ _ ≫ toInducedAlong π P) (snd _ _) ≫ (inducedAlong π P).act) := by
  have h := (isPullback_map_fst (toInducedAlong π P) G').paste_horiz (inducedAlong π P).isPullback
  have h' := P.isPullback
  rw [toInducedAlong_proj] at h
  rw [← toInducedAlong_proj π P, toInducedAlong_proj] at h'
  refine IsPullback.of_bot (v₂₁ := fst _ _) (v₂₂ := (inducedAlong π P).proj) ?_ ?_ h
  · rwa [whiskerLeft_fst, toInducedAlong_proj]
  · rw [act_toInducedAlong, comp_lift_assoc, whiskerLeft_fst_assoc, whiskerLeft_snd]

/-- A torsor is étale over the one induced along an étale homomorphism. -/
theorem etale_toInducedAlong [IsAffineHom G.hom] [Etale π.left] :
    Etale (toInducedAlong π P).left := by
  have h := (isPullback_map_fst (toInducedAlong π P) G').paste_horiz (inducedAlong π P).isPullback
  rw [toInducedAlong_proj] at h
  replace h := h.map (Over.forget B)
  have : IsAffineHom P.proj.left := P.isAffineHom_proj
  have hq : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (lift (fst _ _ ≫ toInducedAlong π P) (snd _ _) ≫ (inducedAlong π P).act).left :=
    ⟨⟨MorphismProperty.of_isPullback h.flip P.surjective,
      MorphismProperty.of_isPullback h.flip P.flat⟩, MorphismProperty.of_isPullback h.flip
        (inferInstanceAs (QuasiCompact P.proj.left))⟩
  refine MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale)
    ((isPullback_act_toInducedAlong π P).map (Over.forget B)).flip hq ?_
  exact MorphismProperty.of_isPullback
    ((FourierMukai.isPullback_snd_whiskerLeft _ π).map (Over.forget B)) ‹Etale π.left›

/-- **Maps of torsors lift along thickenings** like the maps of the induced torsors. -/
theorem exists_lift_inducedMapOver [IsAffineHom G.hom] [Etale π.left] {Y₀ Y' : Over B}
    {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {Q₀ : SchemeTorsor G Y₀} {i : Y₀ ⟶ Y'}
    [IsClosedImmersion i.left] (hi : IsNilpotent i.left.ker) {f : Y' ⟶ Y} {f₀ : Y₀ ⟶ Y}
    (p : MapOver i Q₀ Q) (m₀ : MapOver f₀ Q₀ P)
    (n : MapOver f (inducedAlong π Q) (inducedAlong π P))
    (hn : (inducedMapOver π p).hom ≫ n.hom = (inducedMapOver π m₀).hom) :
    ∃ m : MapOver f Q P, p.hom ≫ m.hom = m₀.hom ∧ inducedMapOver π m = n := by
  let t := toInducedAlong π P
  have : Etale t.left := etale_toInducedAlong π P
  have : IsAffineHom t.left := by
    have := (inducedAlong π P).isAffineHom_proj
    have : IsAffineHom (t.left ≫ (inducedAlong π P).proj.left) := by
      rw [← Over.comp_left, toInducedAlong_proj]
      exact P.isAffineHom_proj
    exact .of_comp _ (inducedAlong π P).proj.left
  have hp : IsPullback p.hom.left Q₀.proj.left Q.proj.left i.left :=
    p.isPullback.map (Over.forget B)
  have : IsClosedImmersion p.hom.left := MorphismProperty.of_isPullback hp.flip ‹_›
  have hip : IsNilpotent p.hom.left.ker := isNilpotent_ker_of_isPullback hp hi
  have w : p.hom ≫ toInducedAlong π Q ≫ n.hom = m₀.hom ≫ t := by
    rw [← toInducedAlong_inducedMapOver_assoc, hn, toInducedAlong_inducedMapOver]
  obtain ⟨h, h₁, h₂⟩ := exists_lift_of_etale t.left p.hom.left hip congr(($w).left)
  let m : Q.tot ⟶ P.tot := Over.homMk h (by
    rw [← Over.w t, reassoc_of% h₂]
    exact Over.w _)
  have hm : p.hom ≫ m = m₀.hom := Over.OverMorphism.ext h₁
  have hm' : m ≫ toInducedAlong π P = toInducedAlong π Q ≫ n.hom := Over.OverMorphism.ext h₂
  have hq : m ≫ P.proj = Q.proj ≫ f := by
    rw [← toInducedAlong_proj π P, reassoc_of% hm', n.isPullback.w, toInducedAlong_proj_assoc]
  have ha : Q.act ≫ m = lift (fst _ _ ≫ m) (snd _ _) ≫ P.act := by
    let j := lift (fst Q₀.tot G ≫ p.hom) (snd _ _)
    have hj : IsPullback j.left (fst Q₀.tot G).left (fst Q.tot G).left p.hom.left :=
      (isPullback_map_fst p.hom G).map (Over.forget B)
    have : IsClosedImmersion j.left := MorphismProperty.of_isPullback hj.flip ‹_›
    have e₁ : j ≫ Q.act ≫ m = j ≫ lift (fst _ _ ≫ m) (snd _ _) ≫ P.act := by
      rw [← reassoc_of% p.act_hom, hm, m₀.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
        Category.assoc, hm]
    have e₂ : (Q.act ≫ m) ≫ t = (lift (fst _ _ ≫ m) (snd _ _) ≫ P.act) ≫ t := by
      rw [Category.assoc, hm', reassoc_of% act_toInducedAlong, n.act_hom, Category.assoc,
        act_toInducedAlong, comp_lift_assoc, comp_lift_assoc]
      simp [hm']
    exact Over.OverMorphism.ext (FormallyUnramified.hom_ext j.left
      (isNilpotent_ker_of_isPullback hj hip) t.left congr(($e₁).left) congr(($e₂).left))
  exact ⟨⟨m, isPullback_of_equivariant m hq ha, ha⟩, hm, (eq_inducedMapOver _ hm'.symm).symm⟩

end Torsors

section Isogenies

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
  {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] {X : Over (Spec (CommRingCat.of k))}

/-- **Maps of bundles lift along thickenings** like the maps of the bundles induced along an
isogeny. -/
theorem exists_lift_isogeny (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (h : IsIsogeny P₁ P₂ φ f) {a b b₀ : (bunStack X (hopfGroup k H₁)).obj} (p : b ⟶ b₀)
    (hp : Function.Surjective ((bunStack X (hopfGroup k H₁)).p.map p).hom)
    (hp₀ : ∀ x y, ((bunStack X (hopfGroup k H₁)).p.map p).hom x = 0 →
      ((bunStack X (hopfGroup k H₁)).p.map p).hom y = 0 → x * y = 0) (g₀ : a ⟶ b₀)
    (n : (bunStackMap X (isogenyHom φ)).obj a ⟶ (bunStackMap X (isogenyHom φ)).obj b)
    (hn : n ≫ (bunStackMap X (isogenyHom φ)).map p = (bunStackMap X (isogenyHom φ)).map g₀) :
    ∃ g : a ⟶ b, g ≫ p = g₀ ∧ (bunStackMap X (isogenyHom φ)).map g = n := by
  have := (etale_isogenyHom h₁ h₂ h).1
  have hi := isNilpotent_ker_SpecMap (f := CommRingCat.ofHom p.map.hom.toRingHom) hp
    ⟨2, (pow_two _).trans (le_bot_iff.1 (Ideal.mul_le.2 fun x hx y hy => hp₀ x y hx hy))⟩
  let q := (algSpec (.of k)).map p.map.op
  have hX : IsPullback (X ◁ q).left (snd X _).left (snd X _).left q.left :=
    (FourierMukai.isPullback_snd_whiskerLeft X q).flip.map (Over.forget _)
  have hq : IsClosedImmersion q.left := .spec_of_surjective _ hp
  have : IsClosedImmersion (X ◁ q).left := MorphismProperty.of_isPullback hX.flip hq
  obtain ⟨m, hm, hm'⟩ := exists_lift_inducedMapOver (isogenyHom φ)
    (isNilpotent_ker_of_isPullback hX hi) p.torsor g₀.torsor n.torsor
    (congrArg (fun m => m.torsor.hom) hn)
  exact ⟨⟨n.map, m⟩, BunPoint.Hom.ext (congrArg (fun m => m.map) hn) hm,
    BunPoint.Hom.ext rfl (congrArg MapOver.hom hm')⟩

end Isogenies

end SatakeTheory.MainEquivalence

end
