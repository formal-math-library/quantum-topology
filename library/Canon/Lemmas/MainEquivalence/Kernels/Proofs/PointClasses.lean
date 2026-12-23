import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.KernelRigidity
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CoverSquares
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ImageClasses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PointKernels

/-!
# Products with a kernel, by classes

Let `K` be an invertible sheaf on `L × V` that is trivial at a point `τ` of `L`, such that morphisms
between families constant along `L` are invertible if they are so at `τ`.  Let a finite group act on
a sheaf on `A × (L × W)`, whose product with `K` has the class of a sheaf from `A × W`.  Then this
product is the inverse image of the sheaf at `τ`, with its action.

## Main results

* `ActedSheaf.exists_iso_of_class`: products with a kernel.
* `IsImageClass.exists_isDirectImage`: direct images of sheaves of given classes.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.MainEquivalence

/-- Functors that reflect isomorphisms between some objects. -/
theorem isIso_of_strict {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {F : A ⥤ B} {v : B ⥤ C} [v.ReflectsIsomorphisms] {F' : A ⥤ C} (hF : F ⋙ v = F') {s : C ⥤ D}
    {m : B ⥤ D} (hs : v ⋙ s = m) {M N : A}
    (h : ∀ g : F'.obj M ⟶ F'.obj N, IsIso (s.map g) → IsIso g) (g : F.obj M ⟶ F.obj N)
    (hg : IsIso (m.map g)) : IsIso g := by
  subst hF hs
  have := h (v.map g) hg
  exact isIso_of_reflects_iso g v

variable {k : Type u} [Field k] [CharZero k]

/-- **Direct images of sheaves of given classes.** -/
theorem IsImageClass.exists_isDirectImage {P S P' : Prestack k} {p : P ⟶ S} {f : SheafClasses P}
    {e : SheafClasses S} (h : IsImageClass p f e) {u : P' ⟶ P} [IsIso u] {p' : P' ⟶ S}
    (w : u ≫ p = p') {R : sheafColours P'} (hR : toSkeleton R = pullbackClass u f)
    {M : sheafColours S} (hM : toSkeleton M = e) :
    ∃ ε : (colourPullback p').obj M ⟶ R, IsDirectImage p' ε := by
  obtain ⟨F, E, ε, hε, rfl, rfl⟩ := h
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hM
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    ((Tori.toSkeleton_colourPullback u F).trans hR.symm)
  have h := (hε.restrictImage_of_isIso w).comp_iso j
  refine ⟨(colourPullback p').map i.hom ≫ MainEquivalence.restrictImage w ε ≫ j.hom, fun N =>
    Eq.mp (congrArg Function.Bijective (funext fun φ => ?_))
      ((h N).comp i.homToEquiv.bijective)⟩
  simp

variable {A L V W : Prestack k} (τ : point k ⟶ L)

/-- Morphisms between families constant along `L` are invertible if they are so at a point. -/
theorem isIso_of_isIso_middleSection {M N : sheafColours (prod A W)}
    (hi : ∀ g : (colourPullback (prod.snd L (prod A W))).obj M ⟶
      (colourPullback (prod.snd L (prod A W))).obj N,
        IsIso ((colourPullback (prod.lift (toPoint _ ≫ τ) (𝟙 (prod A W)))).map g) → IsIso g)
    (g : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj M ⟶
      (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj N)
    (hg : IsIso ((colourPullback (middleSection A W τ)).map g)) : IsIso g := by
  let v : prod L (prod A W) ⟶ prod A (prod L W) :=
    prod.lift (prod.snd _ _ ≫ prod.fst _ _) (prod.map (𝟙 L) (prod.snd A W))
  have : IsIso v := by
    refine ⟨prod.lift (prod.snd _ _ ≫ prod.fst _ _) (prod.map (𝟙 A) (prod.snd L W)),
      prod.hom_ext ?_ (prod.hom_ext ?_ ?_), prod.hom_ext ?_ (prod.hom_ext ?_ ?_)⟩ <;>
    simp only [v, Category.assoc, Category.id_comp, Category.comp_id, prod.lift_fst, prod.lift_snd,
      prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_snd.{u}]
  have h₁ : v ≫ prod.map (𝟙 A) (prod.snd L W) = prod.snd L (prod A W) := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prodMap_fst, prod.lift_fst]
    · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, prod.map_snd]
  have h₂ : prod.lift (toPoint _ ≫ τ) (𝟙 (prod A W)) ≫ v = middleSection A W τ := by
    have h := toPoint_ext (toPoint (prod A W)) (prod.snd A W ≫ toPoint W)
    refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;>
    simp only [v, middleSection, Category.assoc, Category.id_comp, Category.comp_id, prod.lift_fst,
      prod.lift_snd, prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_snd.{u}, h]
  have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso v)
  exact isIso_of_strict (colourPullback_of_comp h₁) (colourPullback_of_comp h₂) hi g hg

variable {H : Type*} [Group H] [Finite H] {s : H → (W ⟶ W)} (hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ))
  {f : W ⟶ V} (hf : ∀ σ, s σ ≫ f = f)

/-- **Products with a kernel that is trivial at a point**, by classes. -/
theorem ActedSheaf.exists_iso_of_class {K : sheafColours (prod L V)}
    (hK : pullbackClass (prod.lift (toPoint V ≫ τ) (𝟙 V)) (toSkeleton K) = 1)
    (C : ActedSheaf fun σ τ => prodMap_of_comp A (prodMap_of_comp L (hs σ τ)))
    {m : SheafClasses (prod A W)}
    (hm : toSkeleton C.obj * pullbackClass (prod.map (𝟙 A) (prod.map (𝟙 L) f) ≫ prod.snd _ _)
      (toSkeleton K) = pullbackClass (prod.map (𝟙 A) (prod.snd L W)) m)
    (hi : ∀ {M N : sheafColours (prod A W)} (g : (colourPullback (prod.snd L (prod A W))).obj M ⟶
      (colourPullback (prod.snd L (prod A W))).obj N),
        IsIso ((colourPullback (prod.lift (toPoint _ ≫ τ) (𝟙 (prod A W)))).map g) → IsIso g) :
    ∃ φ : (overProduct hs L (atPoint τ hs C)).obj ≅ (C.tensor (ofKernel hs hf A K)).obj,
      (overProduct hs L (atPoint τ hs C)).IsEquivariant (C.tensor (ofKernel hs hf A K)) φ.hom := by
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    (((Tori.toSkeleton_colourPullback _ K).trans hK).trans rfl : toSkeleton _ = toSkeleton (𝟙_ _))
  refine C.exists_iso_ofKernel τ hs hf K i ?_ fun g => isIso_of_isIso_middleSection τ hi g
  have h₁ : pullbackClass (middleSection A W τ) (pullbackClass (prod.map (𝟙 A) (prod.map (𝟙 L) f) ≫
      prod.snd _ _) (toSkeleton K)) = 1 := by
    rw [pullbackClass_pullbackClass, middleSection_kernel, ← pullbackClass_pullbackClass, hK,
      map_one]
  have h₂ : m = pullbackClass (middleSection A W τ) (toSkeleton C.obj) := by
    have h := congrArg (pullbackClass (middleSection A W τ)) hm
    rw [map_mul, h₁, mul_one, pullbackClass_pullbackClass, middleSection_snd,
      LanglandsSpectral.RankOne.DerivedPoint.pullbackClass_id_apply] at h
    exact h.symm
  have h₃ : toSkeleton (C.tensor (ofKernel hs hf A K)).obj = _ :=
    (Skeleton.toSkeleton_tensorObj _ _).trans (congrArg (toSkeleton C.obj * ·)
      ((Tori.toSkeleton_colourPullback _ _).trans ((congrArg _
        (Tori.toSkeleton_colourPullback _ K)).trans (pullbackClass_pullbackClass _ _ _))))
  exact (Tori.toSkeleton_colourPullback _ _).trans ((congrArg _
    ((Tori.toSkeleton_colourPullback _ _).trans h₂.symm)).trans (h₃.trans hm).symm)

end SatakeTheory.MainEquivalence

end
