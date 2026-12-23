import Canon.Lemmas.MainEquivalence.LeviTwist.LineIsos
import Canon.Lemmas.MainEquivalence.Lines.Transformations
import Canon.Lemmas.MainEquivalence.UniversalPoints.RestrictedSlices
import Canon.MainEquivalence.KernelAutomorphisms

/-!
# Lines over a part of the base

Let `p : P → B` and `q : P → M` be morphisms of prestacks in groupoids, and let a line on `B` and
one on `M` have isomorphic inverse images on `P`. Then this holds for their restrictions to parts.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.overPartBaseIso`, `overPartLineIso`: the isomorphisms of lines.
* `DerivedGeometry.ClassicalPrestack.restrictPointsMono`: a smaller part.
* `DerivedGeometry.ClassicalPrestack.exists_map_eq_of_hom`: lifts of morphisms of points.
* `DerivedGeometry.ClassicalPrestack.map_kernelAutomorphism_eq`: automorphisms that a morphism kills
  act trivially on the lines that come from its target.
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- Morphisms of prestacks lift morphisms out of images of points. -/
theorem exists_map_eq_of_hom {P M : ClassicalPrestack k}
    (q : P.toBasedCategory ⥤ᵇ M.toBasedCategory) {y : P.obj} {b : M.obj} (m : q.obj y ⟶ b) :
    ∃ (y' : P.obj) (n : y ⟶ y') (_ : b ⟶ q.obj y') (h : M.p.obj b = P.p.obj y'),
      P.p.map n = eqToHom (q.w_obj y).symm ≫ M.p.map m ≫ eqToHom h := by
  obtain ⟨y', n, hn⟩ := P.exists_lift y (eqToHom (q.w_obj y).symm ≫ M.p.map m)
  have h₁ := @IsHomLift.codomain_eq _ _ _ _ P.p _ _ _ _ _ n hn
  have h₂ := @IsHomLift.fac' _ _ _ _ P.p _ _ _ _ _ n hn
  obtain ⟨χ, -, -⟩ := M.existsUnique_factor m (q.map n)
    (eqToHom (h₁.symm.trans (q.w_obj y').symm)) (by
      have h := Functor.congr_hom q.w n
      rw [Functor.comp_map] at h
      rw [h, h₂]
      simp)
  exact ⟨y', n, χ, h₁.symm, by rw [h₂]; simp⟩

/-- A morphism with a retraction is fully faithful, followed by it. -/
theorem bijective_map_of_retraction {M Q : ClassicalPrestack k}
    {z : M.toBasedCategory ⥤ᵇ Q.toBasedCategory} {q : Q.toBasedCategory ⥤ᵇ M.toBasedCategory}
    (β : z.comp q ≅ BasedFunctor.id M.toBasedCategory) (a b : M.obj) :
    Function.Bijective fun f : a ⟶ b => q.map (z.map f) := by
  let i := (BasedNatTrans.forgetful _ _).mapIso β
  have h (f : a ⟶ b) : q.map (z.map f) = i.hom.app a ≫ f ≫ i.inv.app b := by
    have h : q.map (z.map f) ≫ i.hom.app b = i.hom.app a ≫ f := i.hom.naturality f
    exact (Iso.eq_comp_inv (i.app b)).2 h |>.trans (Category.assoc _ _ _)
  exact (funext h : _ = fun f => _) ▸ ((i.app a).symm.homCongr (i.app b).symm).bijective

/-- **Automorphisms that a morphism of prestacks kills act trivially on the lines** that come from
its target. -/
theorem map_kernelAutomorphism_eq {B E V W : ClassicalPrestack k}
    {z : V.toBasedCategory ⥤ᵇ E.toBasedCategory} {q : E.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {p : E.toBasedCategory ⥤ᵇ B.toBasedCategory} {L : StackLine B} {N : StackLine W}
    (e : (N.pullback q).Iso (L.pullback p)) (v : V.obj)
    (n : (kernelAutomorphisms z q).obj v) (s : L.module (p.obj (z.obj v))) :
    L.map (p.map ((fromKernelAutomorphisms z q).map
      (⟨𝟙 v, n⟩ : (⟨v⟩ : AddedPoint _) ⟶ ⟨v⟩))) s = s := by
  have h₁ : (fromKernelAutomorphisms z q).map (⟨𝟙 v, n⟩ : (⟨v⟩ : AddedPoint _) ⟶ ⟨v⟩) =
    KernelAutomorphism.hom n := by
    change z.map (𝟙 v) ≫ KernelAutomorphism.hom n = _
    rw [z.map_id, Category.id_comp]
  rw [h₁]
  obtain ⟨t, rfl⟩ := (e.app (z.obj v)).surjective s
  refine (e.naturality (KernelAutomorphism.hom n) t).symm.trans (congrArg (e.app (z.obj v)) ?_)
  exact (congrArg (fun m => N.map m t) (KernelAutomorphism.map_hom n)).trans (N.map_id _ _)

variable {B P M : ClassicalPrestack k}
  {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory} {q : P.toBasedCategory ⥤ᵇ M.toBasedCategory}
  {T T₀ : ObjectProperty M.obj} (hT : ∀ {a b : M.obj}, (a ⟶ b) → T a → T b)
  (hT₀ : ∀ {a b : M.obj}, (a ⟶ b) → T₀ a → T₀ b) (hTT : ∀ x, T₀ x → T x)
  {W : ObjectProperty B.obj} (hW : ∀ {a b : B.obj}, (a ⟶ b) → W a → W b)
  (h : ∀ y, T (q.obj y) → W (p.obj y)) {L : StackLine B} {N : StackLine M}

/-- An isomorphism of lines over a part of the base. -/
def overPartBaseIso (e : (N.pullback q).Iso (L.pullback p)) :
    ((N.pullback (restrictPointsι M T hT)).pullback (overPartToBase q hT)).Iso
      (L.pullback ((restrictPointsι P (fun y => T (q.obj y)) fun f => hT (q.map f)).comp p)) :=
  (N.pullbackCompIso _ _).trans ((N.pullbackCompIso _ q).symm.trans
    ((e.pullback (restrictPointsι P (fun y => T (q.obj y)) fun f => hT (q.map f))).trans
      (L.pullbackCompIso _ p)))

/-- An isomorphism of lines over a part. -/
def overPartLineIso (e : (N.pullback q).Iso (L.pullback p)) :
    ((N.pullback (restrictPointsι M T hT)).pullback (overPartToBase q hT)).Iso
      ((L.pullback (restrictPointsι B W hW)).pullback (overPartToWhole hT hW h)) :=
  (overPartBaseIso hT e).trans (L.pullbackCompIso _ _).symm

/-- A smaller part of the points. -/
def restrictPointsMono :
    (restrictPoints M T₀ hT₀).toBasedCategory ⥤ᵇ (restrictPoints M T hT).toBasedCategory :=
  restrictPointsLift (restrictPointsι M T₀ hT₀) fun x => hTT x.obj x.property

variable (N) in
/-- Restrictions of a line to a smaller part. -/
def restrictPointsMonoIso : (N.pullback (restrictPointsι M T₀ hT₀)).Iso
    ((N.pullback (restrictPointsι M T hT)).pullback (restrictPointsMono hT hT₀ hTT)) :=
  (N.pullbackCompIso (restrictPointsMono hT hT₀ hTT) (restrictPointsι M T hT)).symm

end DerivedGeometry.ClassicalPrestack

end
