import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceAlong
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalCofinal
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Siftedness passes along right anodyne maps

Restriction along a cofinal map is a weak equivalence of the sections over any map to the base of
a right fibration, as these are the sections of its base change. So a simplicial set with a right
anodyne map from a sifted one is sifted.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.3 and Definition 5.5.8.1.

## Main results

* `SSet.IsCofinal.isWeakEquivalence_restrict`
* `SSet.IsSifted_o.of_rightAnodyne`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {A K K' S S' T X P : SSet.{u}} {p : S ⟶ T} {q : X ⟶ T} {r : P ⟶ S} {g : P ⟶ X}

/-- A map out of a source followed by one of the bases, as a vertex of the maps. -/
theorem map_const_homVertex (a : A ⟶ S) (p : S ⟶ T) {b : A ⟶ T} (h : a ≫ p = b)
    {W : SSet.{u}} {m : SimplexCategoryᵒᵖ} (w : W.obj m) :
    ((ihom A).map p).app m ((const (homVertex_o a) : W ⟶ _).app m w) =
      (const (homVertex_o b) : W ⟶ _).app m w := by
  subst h
  rw [← NatTrans.comp_app_apply, const_comp]
  congr 3

/-- Sections of a base change give sections of the fibration. -/
noncomputable def sectionSpace_o.ofBaseChange (h : IsPullback g r q p) (a : A ⟶ S) {b : A ⟶ T}
    (hb : a ≫ p = b) :
    (sectionSpace_o a r : SSet.{u}) ⟶ (sectionSpace_o b q : SSet.{u}) :=
  Subfunctor.lift ((sectionSpace_o a r).ι ≫ (ihom A).map g) (by
    rintro m - ⟨⟨s, hs⟩, rfl⟩
    change ((ihom A).map q).app m (((ihom A).map g).app m s) = _
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, h.w, Functor.map_comp,
      NatTrans.comp_app_apply, hs]
    exact map_const_homVertex a p hb s)

/-- The sections of a base change are the sections of the fibration. -/
theorem sectionSpace_o.isIso_ofBaseChange (h : IsPullback g r q p) (a : A ⟶ S) {b : A ⟶ T}
    (hb : a ≫ p = b) : IsIso (sectionSpace_o.ofBaseChange h a hb) := by
  have : ∀ m, IsIso ((sectionSpace_o.ofBaseChange h a hb).app m) := fun m ↦ by
    have hm : IsPullback (((ihom A).map g).app m) (((ihom A).map r).app m)
        (((ihom A).map q).app m) (((ihom A).map p).app m) :=
      (h.map (ihom A)).map ((evaluation _ (Type u)).obj m)
    refine (isIso_iff_bijective _).2 ⟨fun s t e ↦ Subtype.ext ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · exact Types.ext_of_isPullback hm (congrArg Subtype.val e) (s.2.trans t.2.symm)
    · obtain ⟨t, ht₁, ht₂⟩ := Types.exists_of_isPullback hm s
        ((const (homVertex_o a)).app m s) (hs.trans (map_const_homVertex a p hb s).symm)
      exact ⟨⟨t, ht₂.trans rfl⟩, Subtype.ext ht₁⟩
  exact NatIso.isIso_of_isIso_app _

/-- Restriction along a cofinal map is a weak equivalence of sections over any map to the base. -/
theorem IsCofinal.isWeakEquivalence_restrict {v : S' ⟶ S} (hv : IsCofinal v) (p : S ⟶ T)
    (hq : IsRightFibration_o q) :
    Canon.IsWeakEquivalence (sectionSpace_o.restrict v p q) := by
  have h : IsPullback (pullback.snd p q) (pullback.fst p q) q p :=
    (IsPullback.of_hasPullback p q).flip
  let e := sectionSpace_o.ofBaseChange h (𝟙 S) (Category.id_comp p)
  let e' := sectionSpace_o.ofBaseChange h (v ≫ 𝟙 S) (b := v ≫ p) (by simp)
  have : IsIso e := sectionSpace_o.isIso_ofBaseChange h _ _
  have : IsIso e' := sectionSpace_o.isIso_ofBaseChange h _ _
  have he : sectionSpace_o.restrict v (𝟙 S) (pullback.fst p q) ≫ e' =
      e ≫ sectionSpace_o.restrict v p q := by
    rw [← cancel_mono (sectionSpace_o (v ≫ p) q).ι]
    change (sectionSpace_o (𝟙 S) _).ι ≫ (MonoidalClosed.pre v).app _ ≫ (ihom S').map _ =
      (sectionSpace_o (𝟙 S) _).ι ≫ (ihom S).map _ ≫ (MonoidalClosed.pre v).app X
    rw [(MonoidalClosed.pre v).naturality]
  refine (Canon.IsWeakEquivalence.of_isIso e).comp_iff_right.1 ?_
  rw [← he]
  exact (hv _ (hq.of_isPullback h)).comp (.of_isIso e')

/-- A composite of cofinal maps is cofinal. -/
theorem IsCofinal.comp {f : A ⟶ K} {g : K ⟶ S} (hf : IsCofinal f) (hg : IsCofinal g) :
    IsCofinal (f ≫ g) := fun _ _ hq ↦
  (sectionSpace_o.isWeakEquivalence_restrict_comp_iff rfl _ _).1
    ((hg _ hq).comp (hf.isWeakEquivalence_restrict _ hq))

/-- A right anodyne map is cofinal. -/
theorem isCofinal_of_rightAnodyne {f : A ⟶ K} (hf : rightAnodyne f) : IsCofinal f :=
  fun _ _ hq ↦ .of_rlp (rlp_restrict_of_rightAnodyne hq hf)

/-- A map with a cofinal composite after a cofinal map is cofinal. -/
theorem IsCofinal.of_comp {f : A ⟶ K} {g : K ⟶ S} (hf : IsCofinal f)
    (hfg : IsCofinal (f ≫ g)) : IsCofinal g := fun _ _ hq ↦
  (hf.isWeakEquivalence_restrict _ hq).comp_iff_left.1
    ((sectionSpace_o.isWeakEquivalence_restrict_comp_iff rfl _ _).2 (hfg _ hq))

/-- Whiskering keeps right anodyne maps. -/
theorem rightAnodyne_whiskerRight {j : K ⟶ K'} (hj : rightAnodyne j) (Y : SSet.{u}) :
    rightAnodyne (j ▷ Y) := by
  have : Mono j := rightAnodyne_le_monomorphisms _ hj
  let C := Subcomplex.range j
  have hC : rightAnodyne C.ι := by
    refine (rightAnodyne.cancel_left_of_respectsIso (Subfunctor.toRange j) _).1 ?_
    rwa [Subfunctor.toRange_ι]
  have h := rightAnodyne_unionProd hC (⊥ : Y.Subcomplex)
  let e : K ⊗ Y ⟶ (C.unionProd (⊥ : Y.Subcomplex) : SSet.{u}) :=
    Subfunctor.lift (j ▷ Y) (by
      rintro m - ⟨x, rfl⟩
      exact Or.inr ⟨⟨x.1, rfl⟩, trivial⟩)
  have : IsIso e := by
    have : ∀ m, IsIso (e.app m) := fun m ↦ (isIso_iff_bijective _).2
      ⟨fun x x' hx ↦ Prod.ext
        (((mono_iff_injective (j.app m)).1 inferInstance) (congrArg (fun z ↦ z.1.1) hx :))
        (congrArg (fun z ↦ z.1.2) hx :),
      fun ⟨⟨k, y⟩, hz⟩ ↦ by
        rcases hz with ⟨-, hy⟩ | ⟨⟨w, hw⟩, -⟩
        · exact hy.elim
        · exact ⟨(w, y), Subtype.ext (Prod.ext hw rfl)⟩⟩
    exact NatIso.isIso_of_isIso_app _
  exact (rightAnodyne.cancel_left_of_respectsIso e _).2 h

/-- The product of two right anodyne maps is right anodyne. -/
theorem rightAnodyne_tensorHom {L L' : SSet.{u}} {i : K ⟶ K'} (hi : rightAnodyne i)
    {j : L ⟶ L'} (hj : rightAnodyne j) : rightAnodyne (i ⊗ₘ j) := by
  rw [MonoidalCategory.tensorHom_def]
  refine rightAnodyne.comp_mem _ _ (rightAnodyne_whiskerRight hi L) ?_
  exact (rightAnodyne.arrow_mk_iso_iff (Arrow.isoMk (β_ _ _) (β_ _ _))).1
    (rightAnodyne_whiskerRight hj K')

/-- A simplicial set with a right anodyne map from a sifted one is sifted. -/
theorem IsSifted_o.of_rightAnodyne {j : K ⟶ K'} (hj : rightAnodyne j) (hK : IsSifted_o K) :
    IsSifted_o K' := by
  refine ⟨hK.1.map fun x ↦ j.app _ x, (isCofinal_of_rightAnodyne hj).of_comp ?_⟩
  have e : j ≫ lift (𝟙 K') (𝟙 K') = lift (𝟙 K) (𝟙 K) ≫ (j ⊗ₘ j) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [e]
  exact hK.2.comp (isCofinal_of_rightAnodyne (rightAnodyne_tensorHom hj hj))

end SSet
