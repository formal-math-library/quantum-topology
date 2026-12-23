import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.LanglandsTheory.UnitLocus.Extension
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.TorsorSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ResidueForm

/-!
# Torsors and loops on thickened schemes

For a smooth group the maps of torsors lift along thickenings of affine schemes, in particular
from an affine scheme to the one over the dual numbers.  On an affine punctured disc the loops that
are `1` modulo `ε` are the points `1 + ε v`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_mapOver_lift`: maps of torsors lift along thickenings.
* `SatakeTheory.CoarseFunctor.DiscCover.exists_loop_eq`: loops that are `1` modulo `ε`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsTheory.UnitLocus (exists_iso_testScheme)
open scoped MonObj

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Lift

variable [Algebra.Smooth k H]

/-- Maps of torsors lift along thickenings of schemes that are isomorphic to affine ones. -/
theorem exists_mapOver_lift_of_isIso {S S₀ : Type u} [CommRing S] [Algebra k S] [CommRing S₀]
    [Algebra k S₀] {π : S →ₐ[k] S₀} (hπ : Function.Surjective π)
    (hker : IsNilpotent (RingHom.ker π.toRingHom)) {T T₀ Y : Over (Spec (CommRingCat.of k))}
    {i : T₀ ⟶ T} {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ T} (hj : IsIso j)
    {j₀ : (Spec (.of S₀)).asOver (Spec (.of k)) ⟶ T₀} (hj₀ : IsIso j₀)
    (w : algHomEquivSpec π ≫ j = j₀ ≫ i) {f : T ⟶ Y} {g : T₀ ⟶ Y} (hf : i ≫ f = g)
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) T}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {P₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) T₀}
    (r : MapOver i P₀ P) (r' : MapOver g P₀ Q) : ∃ a : MapOver f P Q, r.hom ≫ a.hom = r'.hom := by
  obtain ⟨s⟩ := exists_affineRestriction P j
  obtain ⟨s'⟩ := exists_affineRestriction Q (j ≫ f)
  obtain ⟨s₀⟩ := exists_affineRestriction P₀ j₀
  obtain ⟨φ, hφ⟩ := s.exists_hom s₀ r w
  obtain ⟨φ', hφ'⟩ := s'.exists_hom s₀ (ψ := π) r' (by rw [← hf, reassoc_of% w])
  obtain ⟨a, ha⟩ := AffineTorsor.Hom.exists_lift_of_smooth hπ hker φ φ'
  obtain ⟨e, he⟩ := s'.exists_mapOver s a (f := f) (by rw [algHomEquivSpec_id, Category.id_comp])
  have := s₀.isIso_point
  refine ⟨e, (cancel_epi s₀.point).1 ?_⟩
  rw [← hφ', ← ha, algHomEquivSpec_comp, Category.assoc, he, reassoc_of% hφ]

/-- **Maps of torsors lift along thickenings** of an affine base, for a smooth group. -/
theorem exists_mapOver_lift {B B₀ : CommAlgCat.{u} k} {π : B ⟶ B₀}
    (hπ : Function.Surjective π.hom) (hker : IsNilpotent (RingHom.ker π.hom.toRingHom))
    {P Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (testScheme B)}
    {P₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (testScheme B₀)}
    (r : MapOver (testHom π) P₀ P) (r' : MapOver (testHom π) P₀ Q) :
    ∃ a : MapOver (𝟙 (testScheme B)) P Q, r.hom ≫ a.hom = r'.hom :=
  exists_mapOver_lift_of_isIso (j := 𝟙 _) (j₀ := 𝟙 _) hπ hker inferInstance inferInstance
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) r r'

end Lift

section Dual

variable {R Q : CommAlgCat.{u} k} {T T' : Over (Spec (CommRingCat.of k))} {p : T' ⟶ T}
  {e : T' ⟶ testScheme (dual R)} {e₀ : T ⟶ testScheme R} {i : T ⟶ T'}

/-- An affine scheme over the dual numbers is the spectrum of dual numbers. -/
theorem isIso_dualPoint (hp : IsPullback p e e₀ (testHom (dualι R))) (r : R ⟶ Q)
    (u : T ⟶ testScheme Q) [IsIso u] (hu : u ≫ testHom r = e₀) :
    IsIso (dualPoint r (p ≫ u) e (by rw [Category.assoc, hu, hp.w])) := by
  have h : IsPullback (p ≫ u) e (testHom r) (testHom (dualι R)) :=
    hp.of_iso (Iso.refl _) (asIso u) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [hu])
      (by simp)
  have h' : dualPoint r (p ≫ u) e (by rw [Category.assoc, hu, hp.w]) =
      (h.isoIsPullback _ _ (isPullback_dualι r)).hom :=
    dualPoint_hom_ext r (by simp) (by simp)
  rw [h']
  infer_instance

/-- The closed fibre in terms of dual numbers. -/
theorem comp_dualPoint_closed (hi : i ≫ p = 𝟙 T) (hi' : i ≫ e = e₀ ≫ testHom (dualπ R)) (r : R ⟶ Q)
    (u : T ⟶ testScheme Q) (hu : u ≫ testHom r = e₀)
    (h : (p ≫ u) ≫ testHom r = e ≫ testHom (dualι R)) :
    i ≫ dualPoint r (p ≫ u) e h = u ≫ testHom (dualπ Q) := by
  refine dualPoint_hom_ext r ?_ ?_
  · rw [Category.assoc, dualPoint_dualι, ← Category.assoc, hi, Category.id_comp, Category.assoc,
      testHom_comp_dualι_dualπ, Category.comp_id]
  · rw [Category.assoc, dualPoint_dualMap, hi', ← hu, Category.assoc, Category.assoc]
    refine congrArg (u ≫ ·) ?_
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, dualMap_dualπ]

/-- Maps of torsors on an affine scheme lift to the dual numbers. -/
theorem exists_mapOver_dual [Algebra.Smooth k H] [IsAffine T.left]
    (hp : IsPullback p e e₀ (testHom (dualι R))) (hi : i ≫ p = 𝟙 T)
    (hi' : i ≫ e = e₀ ≫ testHom (dualπ R)) {Y : Over (Spec (CommRingCat.of k))} {f : T' ⟶ Y}
    {g : T ⟶ Y} (hf : i ≫ f = g) {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) T'}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {P₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) T} (a : MapOver i P₀ P)
    (b : MapOver g P₀ Q) : ∃ c : MapOver f P Q, a.hom ≫ c.hom = b.hom := by
  obtain ⟨S, ⟨u⟩⟩ := exists_iso_testScheme T
  let r : R ⟶ S := CommAlgCat.ofHom (algHomEquivSpec.symm (u.inv ≫ e₀))
  have hr : testHom r = u.inv ≫ e₀ := algHomEquivSpec.apply_symm_apply (u.inv ≫ e₀)
  have hu : u.hom ≫ testHom r = e₀ := by rw [hr, Iso.hom_inv_id_assoc]
  let d := dualPoint r (p ≫ u.hom) e (by rw [Category.assoc, hu, hp.w])
  have : IsIso d := isIso_dualPoint hp r u.hom hu
  have hd : i ≫ d = u.hom ≫ testHom (dualπ S) := comp_dualPoint_closed hi hi' r u.hom hu _
  have hj : IsIso (inv d) := inferInstance
  have hj₀ : IsIso u.inv := inferInstance
  have hw : testHom (dualπ S) ≫ inv d = u.inv ≫ i := by
    rw [IsIso.comp_inv_eq, Category.assoc, hd, Iso.inv_hom_id_assoc]
  exact exists_mapOver_lift_of_isIso (π := (dualπ S).hom) (fun x => ⟨TrivSqZeroExt.inl x, rfl⟩)
    ⟨2, TrivSqZeroExt.kerIdeal_sq S S⟩ hj hj₀ hw hf a b

/-- Sections of a torsor on an affine scheme lift to the dual numbers. -/
theorem exists_section_dual [Algebra.Smooth k H] [IsAffine T.left]
    (hp : IsPullback p e e₀ (testHom (dualι R))) (hi : i ≫ p = 𝟙 T)
    (hi' : i ≫ e = e₀ ≫ testHom (dualπ R)) {Y : Over (Spec (CommRingCat.of k))} {f : T' ⟶ Y}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {s : T ⟶ Q.tot}
    (hs : s ≫ Q.proj = i ≫ f) : ∃ s' : T' ⟶ Q.tot, s' ≫ Q.proj = f ∧ i ≫ s' = s := by
  have := DiscCover.flat_hopfGroup (k := k) (H := H)
  have := DiscCover.locallyOfFinitePresentation_hopfGroup (k := k) (H := H)
  let G := (Spec (.of H)).asOver (Spec (.of k))
  obtain ⟨c, hc⟩ := exists_mapOver_dual hp hi hi' rfl
    (ofPoint (trivial G T') (i ≫ unitSection G T') (comp_unitSection_proj i)) (ofPoint Q s hs)
  refine ⟨unitSection G T' ≫ c.hom, ?_, ?_⟩
  · rw [Category.assoc, c.isPullback.w, ← Category.assoc]
    exact (congrArg (· ≫ f) (lift_fst _ _)).trans (Category.id_comp _)
  · have h := unitSection G T ≫= hc
    rwa [← Category.assoc, unitSection_ofPoint, unitSection_ofPoint, Category.assoc] at h

end Dual

namespace DiscCover

variable {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}

/-- Fibre products with the dual numbers. -/
theorem isPullback_comp_snd {T T' : Over (Spec (CommRingCat.of k))} {p : T' ⟶ T}
    {e : T' ⟶ X ⊗ testScheme (dual R)} {e₀ : T ⟶ X ⊗ testScheme R}
    (h : IsPullback p e e₀ (X ◁ testHom (dualι R))) : IsPullback p
      (e ≫ snd X (testScheme (dual R))) (e₀ ≫ snd X (testScheme R)) (testHom (dualι R)) :=
  h.paste_vert (BeilinsonDrinfeld.isPullback_whiskerLeft_snd X (testHom (dualι R)))

variable (C : DiscCover (X ⊗ testScheme R))

/-- The punctured disc over the dual numbers is a fibre product. -/
theorem isPullback_thickFst_punctured :
    IsPullback C.thickFst.punctured C.thick.puncι C.puncι (X ◁ testHom (dualι R)) := by
  have h : C.thick.puncι = pullback.snd (C.toOff ≫ C.offι) (X ◁ testHom (dualι R)) :=
    pullback.lift_snd _ _ _
  rw [h]
  exact IsPullback.of_hasPullback _ _

variable {C} {Q : CommAlgCat.{u} k}

/-- **Loops that are `1` modulo `ε`** are of the form `1 + ε v` if the punctured disc is affine. -/
theorem exists_loop_eq (r : R ⟶ Q) (u : C.punctured ⟶ testScheme Q) [IsIso u]
    (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R))
    {γ : C.thick.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    (hγ : C.closed.punctured ≫ γ = 1) : ∃ v : tangentSpace k H Q, loop r u hu v = γ := by
  have hp := isPullback_comp_snd C.isPullback_thickFst_punctured
  let d := dualPoint r (C.thickFst.punctured ≫ u) _ (thickFst_punctured_comp r u hu)
  have : IsIso d := isIso_dualPoint hp r u hu
  have hd : C.closed.punctured ≫ d = u ≫ testHom (dualπ Q) :=
    comp_dualPoint_closed closed_comp_thickFst.2
      (by rw [Hom.punctured_comp_puncι_assoc, whiskerLeft_snd, Category.assoc]) r u hu _
  obtain ⟨g, hg⟩ := (groupPoint_bijective (H := H) (dual Q)).2 (inv d ≫ γ)
  obtain ⟨v, hv⟩ := exists_tangentPoint_eq (g := g) ((groupPoint_bijective Q).1 (by
    refine (testHom_groupPoint (dualπ Q) g).symm.trans ((cancel_epi u).1 ?_)
    rw [hg, ← Category.assoc, ← hd, Category.assoc, IsIso.hom_inv_id_assoc, hγ, groupPoint_one,
      MonObj.comp_one]))
  refine ⟨v, ?_⟩
  change d ≫ groupPoint (A := dual Q) (tangentPoint v) = γ
  rw [hv, hg, IsIso.hom_inv_id_assoc]

variable [Algebra.Smooth k H]
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))}

/-- **Frames on an affine disc extend** over the dual numbers. -/
theorem exists_thick_frame [IsAffine C.disc.left] {s : C.disc ⟶ E.tot}
    (hs : s ≫ E.proj = C.discι ≫ X ◁ testHom (dualπ R)) :
    ∃ s' : C.thick.disc ⟶ E.tot, s' ≫ E.proj = C.thick.discι ∧ C.closed.disc ≫ s' = s :=
  exists_section_dual (isPullback_comp_snd (IsPullback.of_hasPullback C.discι _))
    (pullback.lift_fst _ _ _) (by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) C.closed.disc_comp).trans ?_)
      rw [Category.assoc, Category.assoc, whiskerLeft_snd])
    (hs.trans C.closed.disc_comp.symm)

/-- **Deformations are constant on an affine open.** -/
theorem exists_constantMap_comp [IsAffine C.off.left]
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off}
    (b : MapOver (C.offι ≫ X ◁ testHom (dualπ R)) P E) :
    ∃ c : MapOver C.thick.offι (P.pullback C.thickFst.off) E,
      (constantMap P).hom ≫ c.hom = b.hom :=
  exists_mapOver_dual (isPullback_comp_snd (IsPullback.of_hasPullback C.offι _))
    closed_comp_thickFst.1 (by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) C.closed.off_comp).trans ?_)
      rw [Category.assoc, Category.assoc, whiskerLeft_snd])
    C.closed.off_comp (constantMap P) b

end DiscCover

end SatakeTheory.CoarseFunctor

end
