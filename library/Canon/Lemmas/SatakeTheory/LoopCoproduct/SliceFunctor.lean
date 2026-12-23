/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ClosedPart
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FibreRestriction

/-!
# Functors that are the direct image from a fibre on generators

Let `i : F ⟶ T` be a closed immersion and `J` a fully faithful triangulated functor from the objects
on `F` to those on `T` that agrees with `i_*` on generators, object by object. Then the values of
`J` are direct images along `i`, and supports are respected. So a class `g : M ⟶ J M₀⟦e⟧` that makes
`M₀` the restriction of `M` restricts the part of `M` off an open to that of `M₀`, and it
corepresents.

## Main definitions

* `SatakeTheory.LoopCoproduct.IsSliceFunctor`

## Main results

* `SatakeTheory.LoopCoproduct.IsSliceFunctor.vanishesOn_obj`: supports are respected.
* `SatakeTheory.LoopCoproduct.IsSliceFunctor.bijective_comp`: such a class corepresents.
* `SatakeTheory.LoopCoproduct.IsSliceFunctor.restrictsBijectively`: restriction to the fibre.
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace Opposite
  ClassicalLanglands.ProperComparison LanglandsSatake

noncomputable section

namespace SatakeTheory.LoopCoproduct

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  {O : Operations H} {F T X : SmoothVariety k}

section ClosedPart

variable {U : X.obj.left.Opens}

/-- Being the part off an open passes to isomorphic functors. -/
theorem IsClosedPart.map_of_iso {C : Type*} [Category* C] {G G' : C ⥤ H X} (α : G ≅ G') {M K : C}
    {t : M ⟶ K} (ht : IsClosedPart O U (G.map t)) : IsClosedPart O U (G'.map t) := by
  obtain ⟨h₀, h₁⟩ := (isClosedPart_iff_points O _).1 ht
  exact (isClosedPart_iff_points O _).2
    ⟨fun y hy => (h₀ y hy).of_iso ((O.star y).mapIso (α.symm.app K)), fun y hy =>
      (NatIso.isIso_map_iff (Functor.isoWhiskerRight α (O.star y)) t).1 (h₁ y hy)⟩

/-- Shifts of the part off an open. -/
theorem IsClosedPart.shift {M K : H X} {t : M ⟶ K} (ht : IsClosedPart O U t) (n : ℤ) :
    IsClosedPart O U (t⟦n⟧' ) := by
  obtain ⟨h₀, h₁⟩ := (isClosedPart_iff_points O _).1 ht
  exact (isClosedPart_iff_points O _).2
    ⟨fun y hy => ((shiftFunctor _ n).map_isZero (h₀ y hy)).of_iso
      (((O.star y).commShiftIso n).app K), fun y hy =>
        haveI := h₁ y hy
        (NatIso.isIso_map_iff ((O.star y).commShiftIso n) t).2
          (inferInstanceAs (IsIso ((shiftFunctor (H point) n).map ((O.star y).map t))))⟩

/-- The parts off an open after an isomorphism. -/
theorem IsClosedPart.iso_comp {M M' K : H X} {t : M ⟶ K} (ht : IsClosedPart O U t) (f : M' ⟶ M)
    [IsIso f] : IsClosedPart O U (f ≫ t) :=
  ⟨ht.vanishesOn, fun N hN => by
    have h := (asIso f).symm.homFromEquiv.bijective.comp (ht.bijective N hN)
    convert h using 2 with g
    simp [Iso.homFromEquiv]⟩

/-- A map between two parts of one object off an open is invertible. -/
theorem IsClosedPart.isIso_of_comp {M K K' : H X} {t : M ⟶ K} (ht : IsClosedPart O U t)
    {r : K ⟶ K'} (h : IsClosedPart O U (t ≫ r)) : IsIso r := by
  obtain ⟨e, he⟩ := ht.exists_iso (Iso.refl M) h
  rw [← (ht.bijective K' h.vanishesOn).1 (he.trans (Category.id_comp _))]
  infer_instance

/-- In a triangle `M ⟶ K ⟶ C ⟶` with `K` vanishing on an open and without maps from `C` to the
objects vanishing on it, `K` is the part of `M` off the open. -/
theorem isClosedPart_of_eq_zero {M K C : H X} {t : M ⟶ K} {a : K ⟶ C} {b : C ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk t a b ∈ distTriang _) (hK : O.vanishesOn X U K)
    (h : ∀ N, O.vanishesOn X U N → ∀ f : C ⟶ N, f = 0) : IsClosedPart O U t := by
  refine ⟨hK, fun N hN => ⟨fun g g' hg => sub_eq_zero.1 ?_, fun f => ?_⟩⟩
  · obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ _ hT (g - g') (by
      dsimp only at hg
      change t ≫ (g - g') = 0
      rw [Preadditive.comp_sub, hg, sub_self])
    rw [hf, h N hN f]
    exact comp_zero
  · obtain ⟨g, hg⟩ : ∃ g : K⟦(1 : ℤ)⟧ ⟶ N⟦(1 : ℤ)⟧, f⟦(1 : ℤ)⟧' = (-t⟦(1 : ℤ)⟧' ) ≫ g :=
      Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) (f⟦(1 : ℤ)⟧' )
        (h _ (vanishesOn_shift O hN 1) _)
    obtain ⟨g', rfl⟩ := (shiftFunctor (H X) (1 : ℤ)).map_surjective g
    refine ⟨-g', (shiftFunctor (H X) (1 : ℤ)).map_injective ?_⟩
    rw [hg]
    simp

end ClosedPart

/-- On the objects in `S` the functor `J` agrees with the direct image along `i`, object by object,
and those of them that vanish on an open generate all objects that do. -/
structure IsSliceFunctor (O : Operations H) (i : F ⟶ T) (J : H F ⥤ H T) (S : ObjectProperty (H F)) :
    Prop where
  /-- On the generators the functor is the direct image. -/
  nonempty_iso (M : H F) (hM : S M) : Nonempty (J.obj M ≅ (O.push i).obj M)
  /-- The generators vanishing on an open give all such objects. -/
  generates (V : F.obj.left.Opens) (Q : ObjectProperty (H F)) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] (h : ∀ M, S M → O.vanishesOn F V M → Q M) (N : H F)
    (hN : O.vanishesOn F V N) : Q N

namespace IsSliceFunctor

variable {i : F ⟶ T} [IsClosedImmersion (toSchemeHom i)] {J : H F ⥤ H T} [J.CommShift ℤ]
  [J.IsTriangulated] [J.Full] [J.Faithful] {S : ObjectProperty (H F)}
  (hJ : IsSliceFunctor O i J S)

include hJ

omit [J.Full] [J.Faithful] in
/-- The values are direct images. -/
theorem exists_iso_push (N : H F) : ∃ N', Nonempty (J.obj N ≅ (O.push i).obj N') := by
  have := (O.pushFullyFaithful_of_isClosedImmersion i).full
  have := (O.pushFullyFaithful_of_isClosedImmersion i).faithful
  obtain ⟨N', ⟨e⟩⟩ := hJ.generates ⊥ ((O.push i).essImage.inverseImage J)
    (fun M hM _ => ⟨M, ⟨(hJ.nonempty_iso M hM).some.symm⟩⟩) N (O.vanishesOn_bot N)
  exact ⟨N', ⟨e.symm⟩⟩

omit [J.Full] [J.Faithful] in
/-- Restriction to the fibre is bijective on the maps to shifts of the values. -/
theorem bijective_star_map (M : H T) (N : H F) (n : ℤ) :
    Function.Bijective fun f : M ⟶ (J.obj N)⟦n⟧ => (O.star i).map f := by
  obtain ⟨N', ⟨e⟩⟩ := hJ.exists_iso_push N
  exact bijective_star_map_push O i M
    ((shiftFunctor _ n).mapIso e ≪≫ ((O.push i).commShiftIso n).symm.app N')

omit [J.Full] [J.Faithful] [J.CommShift ℤ] [J.IsTriangulated] in
/-- Restricted to the fibre the value at a generator is the generator. -/
theorem nonempty_star_iso (M : H F) (hM : S M) : Nonempty ((O.star i).obj (J.obj M) ≅ M) := by
  have := (O.pushFullyFaithful_of_isClosedImmersion i).full
  have := (O.pushFullyFaithful_of_isClosedImmersion i).faithful
  obtain ⟨e⟩ := hJ.nonempty_iso M hM
  exact ⟨(O.star i).mapIso e ≪≫ asIso ((O.starAdj i).counit.app M)⟩

omit [J.Full] [J.Faithful] in
/-- Restricted to the fibre the values at the objects vanishing on an open vanish on it. -/
theorem vanishesOn_star_obj {V : F.obj.left.Opens} {N : H F} (hN : O.vanishesOn F V N) :
    O.vanishesOn F V ((O.star i).obj (J.obj N)) := by
  have := Triangulated.isTriangulated_kernel (O.pull (openInclusion F V))
  have := Triangulated.isClosedUnderIsomorphisms_kernel (O.pull (openInclusion F V))
  exact hJ.generates V ((O.vanishesOn F V).inverseImage (J ⋙ O.star i)) (fun M hM hV =>
    (O.vanishesOn F V).prop_of_iso (hJ.nonempty_star_iso M hM).some.symm hV) N hN

omit [J.Full] [J.Faithful] in
/-- **Supports are respected.** -/
theorem vanishesOn_obj {U : T.obj.left.Opens} {V : F.obj.left.Opens}
    (hV : ∀ y : point ⟶ F, pointImage y ∈ V ↔ pointImage (y ≫ i) ∈ U) {N : H F}
    (hN : O.vanishesOn F V N) : O.vanishesOn T U (J.obj N) := by
  have := (O.pushFullyFaithful_of_isClosedImmersion i).full
  have := (O.pushFullyFaithful_of_isClosedImmersion i).faithful
  obtain ⟨N', ⟨b⟩⟩ := hJ.exists_iso_push N
  refine (O.vanishesOn T U).prop_of_iso b.symm
    (O.vanishesOn_push i (vanishesOn_of_points O fun y hy => ?_))
  exact (O.isZero_star_of_vanishesOn (hJ.vanishesOn_star_obj hN) y fun p =>
    Subsingleton.elim default p ▸ (hV y).2 hy).of_iso ((O.star y).mapIso
      ((asIso ((O.starAdj i).counit.app N')).symm ≪≫ (O.star i).mapIso b.symm))

omit [J.Faithful] in
/-- **Parts off an open** are respected. -/
theorem isClosedPart_star_map {V : F.obj.left.Opens} {M K : H F} {t : M ⟶ K}
    (ht : IsClosedPart O V t) : IsClosedPart O V ((O.star i).map (J.map t)) := by
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle t
  let σ := J ⋙ O.star i
  refine isClosedPart_of_eq_zero (σ.map_distinguished _ hT) (hJ.vanishesOn_star_obj ht.vanishesOn)
    fun N hN f => ?_
  have := hJ.generates V (preadditiveCoyoneda.obj (op (σ.obj C))).homologicalKernel
    (fun M hM hV n => ?_) N hN
  · have h := AddCommGrpCat.subsingleton_of_isZero (this 0)
    exact (cancel_mono ((shiftFunctorZero (H F) ℤ).inv.app N)).1
      (@Subsingleton.elim (σ.obj C ⟶ N⟦(0 : ℤ)⟧) h _ _)
  · refine @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_of_forall_eq 0 fun f => ?_)
    change σ.obj C ⟶ M⟦n⟧ at f
    obtain ⟨e⟩ := hJ.nonempty_star_iso M hM
    let c : (O.star i).obj ((J.obj M)⟦n⟧) ≅ M⟦n⟧ :=
      ((O.star i).commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso e
    obtain ⟨g, hg⟩ := (hJ.bijective_star_map (J.obj C) M n).2 (f ≫ c.inv)
    obtain ⟨g', hg'⟩ := J.map_surjective (g ≫ (J.commShiftIso n).inv.app M)
    have h0 : g' = 0 := ht.eq_zero hT (vanishesOn_shift O hV n) g'
    rw [h0, J.map_zero] at hg'
    have hg0 : g = 0 := (cancel_mono ((J.commShiftIso n).inv.app M)).1
      (hg'.symm.trans zero_comp.symm)
    rw [hg0] at hg
    exact (cancel_mono c.inv).1 (hg.symm.trans ((Functor.map_zero _ _ _).trans zero_comp.symm))

section Class

variable {M : H T} {M₀ : H F} {e : ℤ} {g : M ⟶ (J.obj M₀)⟦e⟧}

omit [J.Faithful] in
/-- **A class with the endomorphisms of `M₀` as its multiples** restricts to an isomorphism on the
fibre, when there is one. -/
theorem isIso_star_map_class (w : (O.star i).obj M ≅ (O.star i).obj ((J.obj M₀)⟦e⟧))
    (hg : Function.Bijective fun y : M₀ ⟶ M₀ => g ≫ (J.map y)⟦e⟧' ) :
    IsIso ((O.star i).map g) := by
  obtain ⟨w', hw'⟩ := (hJ.bijective_star_map M M₀ e).2 w.hom
  obtain ⟨y, rfl⟩ := hg.2 w'
  let u : (J.obj M₀)⟦e⟧ ⟶ (J.obj M₀)⟦e⟧ := (J.map y)⟦e⟧'
  have hu : (O.star i).map g ≫ (O.star i).map u = w.hom := ((O.star i).map_comp _ _).symm.trans hw'
  obtain ⟨v, hv⟩ := (hJ.bijective_star_map ((J.obj M₀)⟦e⟧) M₀ e).2
    ((O.star i).map u ≫ w.inv ≫ (O.star i).map g)
  obtain ⟨v', rfl⟩ := (shiftFunctor (H T) e).map_surjective v
  obtain ⟨y', rfl⟩ := J.map_surjective v'
  have h : g ≫ (J.map y')⟦e⟧' = g := (hJ.bijective_star_map M M₀ e).1 (by
    dsimp only at hv ⊢
    rw [Functor.map_comp, hv, reassoc_of% hu, w.hom_inv_id_assoc])
  obtain rfl : y' = 𝟙 M₀ := hg.1 (by simpa using h)
  refine ⟨(O.star i).map u ≫ w.inv, ?_, ?_⟩
  · rw [← Category.assoc, hu, w.hom_inv_id]
  · dsimp only at hv
    rw [Category.assoc, ← hv]
    simp

variable [IsIso ((O.star i).map g)]

/-- **The class corepresents**: its multiples are the maps from `M₀`. -/
theorem bijective_comp (N₀ : H F) :
    Function.Bijective fun y : M₀ ⟶ N₀ => g ≫ (J.map y)⟦e⟧' := by
  refine (Function.Bijective.of_comp_iff' (hJ.bijective_star_map M N₀ e) _).1 ?_
  have h : (fun f : M ⟶ (J.obj N₀)⟦e⟧ => (O.star i).map f) ∘
      (fun y : M₀ ⟶ N₀ => g ≫ (J.map y)⟦e⟧' ) = (asIso ((O.star i).map g)).symm.homFromEquiv ∘
        (fun f : (J.obj M₀)⟦e⟧ ⟶ (J.obj N₀)⟦e⟧ => (O.star i).map f) ∘
          (fun y : M₀ ⟶ N₀ => (J.map y)⟦e⟧' ) := by
    funext y
    simp [Iso.homFromEquiv]
  rw [h]
  exact (Equiv.bijective _).comp ((hJ.bijective_star_map _ N₀ e).comp
    (((Functor.FullyFaithful.ofFullyFaithful J).comp
      (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (H T) e))).homEquiv.bijective))

variable {U : T.obj.left.Opens} {V : F.obj.left.Opens}
  (hV : ∀ y : point ⟶ F, pointImage y ∈ V ↔ pointImage (y ≫ i) ∈ U) {K : H T} {t : M ⟶ K}
  (ht : IsClosedPart O U t) {K₀ : H F} {t₀ : M₀ ⟶ K₀} (ht₀ : IsClosedPart O V t₀)
  {r : K ⟶ (J.obj K₀)⟦e⟧} (hr : t ≫ r = g ≫ (J.map t₀)⟦e⟧' )

include hV ht ht₀ hr

omit [J.Faithful] in
/-- **The restriction of parts off an open** is that to the fibre. -/
theorem isIso_star_map_restriction : IsIso ((O.star i).map r) := by
  refine (ht.star i hV).isIso_of_comp ?_
  rw [← Functor.map_comp, hr, Functor.map_comp]
  exact (((hJ.isClosedPart_star_map ht₀).shift e).map_of_iso
    (G := O.star i ⋙ shiftFunctor (H F) e) (G' := shiftFunctor (H T) e ⋙ O.star i)
      ((O.star i).commShiftIso e).symm).iso_comp _

omit [J.Faithful] in
/-- Following by the restriction is bijective where inverse image to the fibre is. -/
theorem bijective_comp_restriction {A : H T} {a : ℤ}
    (h : Function.Bijective fun f : A ⟶ K⟦a⟧ => (O.star i).map f) :
    Function.Bijective fun f : A ⟶ K⟦a⟧ => f ≫ r⟦a⟧' := by
  have := hJ.isIso_star_map_restriction hV ht ht₀ hr
  have : IsIso ((O.star i).map (r⟦a⟧' )) := (NatIso.isIso_map_iff ((O.star i).commShiftIso a) r).2
    (inferInstanceAs (IsIso ((shiftFunctor (H F) a).map ((O.star i).map r))))
  have hb : Function.Bijective fun f : A ⟶ ((J.obj K₀)⟦e⟧)⟦a⟧ => (O.star i).map f := by
    obtain ⟨N', ⟨c⟩⟩ := hJ.exists_iso_push K₀
    exact bijective_star_map_push O i A ((shiftFunctor _ a).mapIso ((shiftFunctor _ e).mapIso c ≪≫
      ((O.push i).commShiftIso e).symm.app N') ≪≫ ((O.push i).commShiftIso a).symm.app _)
  refine (Function.Bijective.of_comp_iff' hb _).1 ?_
  have he : (fun f : A ⟶ ((J.obj K₀)⟦e⟧)⟦a⟧ => (O.star i).map f) ∘
      (fun f : A ⟶ K⟦a⟧ => f ≫ r⟦a⟧' ) = (asIso ((O.star i).map (r⟦a⟧' ))).homToEquiv ∘
        fun f : A ⟶ K⟦a⟧ => (O.star i).map f := by
    funext f
    simp [Iso.homToEquiv]
  rw [he]
  exact (Equiv.bijective _).comp h

omit hr in
/-- **Restriction to the fibre of the classes on a closed subset.** -/
theorem restrictsBijectively
    (h : ∀ a : ℤ, Function.Bijective fun f : M ⟶ K⟦a⟧ => (O.star i).map f) :
    RestrictsBijectively J g t t₀ := by
  obtain ⟨r, hr⟩ := (ht.bijective _ (vanishesOn_shift O
    (hJ.vanishesOn_obj hV ht₀.vanishesOn) e)).2 (g ≫ (J.map t₀)⟦e⟧' )
  refine ⟨r, hr, fun a => ⟨?_, ?_⟩⟩
  · have := ((shiftFunctorAdd' (H T) e a (e + a) rfl).symm.app (J.obj K₀)).homToEquiv.bijective.comp
      (hJ.bijective_comp_restriction hV ht ht₀ hr (h a))
    convert this using 2 with y
    simp [ShiftedHom.comp, Iso.homToEquiv]
  · have := ((shiftFunctor (H T) e).mapIso ((J.commShiftIso a).app K₀) ≪≫
      (shiftFunctorAdd' (H T) a e (e + a) (add_comm a e)).symm.app
        (J.obj K₀)).homToEquiv.bijective.comp (hJ.bijective_comp (g := g) (K₀⟦a⟧))
    convert this using 2 with y
    simp [ShiftedHom.comp, ShiftedHom.map, Iso.homToEquiv]

end Class

end IsSliceFunctor

end SatakeTheory.LoopCoproduct

end
