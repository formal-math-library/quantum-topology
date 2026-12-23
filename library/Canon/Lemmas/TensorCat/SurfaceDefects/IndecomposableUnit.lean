/-
A bimodule category is indecomposable exactly when the identity is a simple bimodule endofunctor.
-/
import Canon.Lemmas.TensorCat.KongZheng.EndCentre
import Canon.Lemmas.TensorCat.UnitComponentFamily
import Canon.TensorCat.TC.Indecomposable

/-!
# Indecomposable bimodule categories and simple units

An idempotent bimodule endotransformation `e` of the identity of `M` splits every object, and
the objects on which `e` is the identity, respectively zero, decompose `M`.  Conversely a
decomposition gives the projection onto one of the parts as such an idempotent.

* `TensorCat.FinBimodCat.IsIndecomposable.idem_eq`: for indecomposable `M` such an idempotent is
  zero or the identity.
* `TensorCat.FinBimodCat.IsIndecomposable.isFusion_oppositeEndCat`: then the bimodule endofunctors
  form a fusion category.
* `TensorCat.FinBimodCat.isIndecomposable_of_idem`: the converse.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]

namespace FinBimodCat

variable {C D : FinTensorCat.{w, v, u} k} {M : FinBimodCat k C D}

/-- A transformation of the identity commutes with the left action. -/
theorem id_app_actionLeft (η : 𝟙 M ⟶ 𝟙 M) (c : C.carrier) (m : M.carrier) :
    η.1.app (c ⊙ₗ m) = c ⊴ₗ η.1.app m := by
  have h : 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ η.1.app m = η.1.app (c ⊙ₗ m) ≫ 𝟙 (c ⊙ₗ m) := η.2.1 c m
  exact ((Category.comp_id _).symm.trans (h.symm.trans (Category.id_comp _)))

/-- A transformation of the identity commutes with the right action. -/
theorem id_app_actionRight (η : 𝟙 M ⟶ 𝟙 M) (m : M.carrier) (d : D.carrier) :
    η.1.app (m ⊙ᵣ d) = η.1.app m ⊵ᵣ d := by
  have h : 𝟙 (m ⊙ᵣ d) ≫ η.1.app m ⊵ᵣ d = η.1.app (m ⊙ᵣ d) ≫ 𝟙 (m ⊙ᵣ d) := η.2.2 m d
  exact ((Category.comp_id _).symm.trans (h.symm.trans (Category.id_comp _)))

/-- In an indecomposable bimodule category an idempotent transformation of the identity is zero
or the identity. -/
theorem IsIndecomposable.idem_eq (hM : M.IsIndecomposable) (η : 𝟙 M ⟶ 𝟙 M)
    (hη : ∀ m : M.carrier, η.1.app m ≫ η.1.app m = η.1.app m) :
    (∀ m : M.carrier, η.1.app m = 0) ∨ ∀ m : M.carrier, η.1.app m = 𝟙 m := by
  obtain ⟨ab, -⟩ := M.isFiniteAbelian.abelian
  have : IsIdempotentComplete M.carrier :=
    letI := ab
    Idempotents.isIdempotentComplete_of_abelian M.carrier
  let t : ∀ m : M.carrier, m ⟶ m := fun m => η.1.app m
  have hnat : ∀ {m m' : M.carrier} (g : m ⟶ m'), g ≫ t m' = t m ≫ g := fun g => η.1.naturality g
  have hl : ∀ (c : C.carrier) (m : M.carrier), t (c ⊙ₗ m) = c ⊴ₗ t m := id_app_actionLeft η
  have hr : ∀ (m : M.carrier) (d : D.carrier), t (m ⊙ᵣ d) = t m ⊵ᵣ d := id_app_actionRight η
  have htt : ∀ m, t m ≫ t m = t m := hη
  have htt' : ∀ m : M.carrier, (𝟙 m - t m) ≫ (𝟙 m - t m) = 𝟙 m - t m := fun m => by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, Category.id_comp, htt, sub_self, sub_zero]
  have key := hM.2 (fun m => t m = 𝟙 m) (fun m => t m = 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rcases key with h | h
    · refine Or.inl fun m => ?_
      obtain ⟨p, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split m (t m) (hη m)
      have hp : t p = 𝟙 p := by
        have h' : (t p ≫ i) ≫ r = 𝟙 p := by
          rw [← hnat i, ← hri, reassoc_of% hir, hir]
        rwa [Category.assoc, hir, Category.comp_id] at h'
      change t m = 0
      rw [← hri, (h p hp).eq_of_src i 0, comp_zero]
    · refine Or.inr fun m => ?_
      obtain ⟨q, i, r, hir, hri⟩ :=
        IsIdempotentComplete.idempotents_split m (𝟙 m - t m) (htt' m)
      have hq : t q = 0 := by
        have h' : (t q ≫ i) ≫ r = 0 := by
          have e : i ≫ t m = i - i ≫ (r ≫ i) := by rw [hri]; simp
          rw [← hnat i, e, reassoc_of% hir, sub_self, zero_comp]
        rwa [Category.assoc, hir, Category.comp_id] at h'
      change t m = 𝟙 m
      refine (sub_eq_zero.1 ?_).symm
      rw [← hri, (h q hq).eq_of_src i 0, comp_zero]
  · intro c m h
    rw [hl, h, MonoidalLeftAction.actionHomRight_id]
  · intro m d h
    rw [hr, h, MonoidalRightAction.id_actionHomLeft]
  · intro c m h
    obtain ⟨hc, -, -⟩ := M.leftAction_bilinear.1 c
    rw [hl, h]
    exact ((MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c).map_zero _ _
  · intro m d h
    obtain ⟨hd, -, -⟩ := M.rightAction_bilinear.1 d
    rw [hr, h]
    exact ((MonoidalRightAction.curriedAction D.carrier M.carrier).obj d).map_zero _ _
  · intro m
    obtain ⟨p, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split m (t m) (hη m)
    obtain ⟨q, i', r', hir', hri'⟩ :=
      IsIdempotentComplete.idempotents_split m (𝟙 m - t m) (htt' m)
    have hp : t p = 𝟙 p := by
      have h' : (t p ≫ i) ≫ r = 𝟙 p := by
        rw [← hnat i, ← hri, reassoc_of% hir, hir]
      rwa [Category.assoc, hir, Category.comp_id] at h'
    have hq : t q = 0 := by
      have h' : (t q ≫ i') ≫ r' = 0 := by
        have e : i' ≫ t m = i' - i' ≫ (r' ≫ i') := by rw [hri']; simp
        rw [← hnat i', e, reassoc_of% hir', sub_self, zero_comp]
      rwa [Category.assoc, hir', Category.comp_id] at h'
    have h₁ : i ≫ r' = 0 := by
      rw [← Category.id_comp i, ← hp, Category.assoc, ← hnat (i ≫ r'), hq, comp_zero]
    have h₂ : i' ≫ r = 0 := by
      rw [← Category.comp_id r, ← hp, ← Category.assoc, hnat (i' ≫ r), hq, zero_comp]
    let b : BinaryBicone p q :=
      { pt := m, fst := r, snd := r', inl := i, inr := i', inl_fst := hir, inl_snd := h₁,
        inr_fst := h₂, inr_snd := hir' }
    exact ⟨p, q, b, hp, hq, ⟨isBinaryBilimitOfTotal b (by
      change r ≫ i + r' ≫ i' = 𝟙 m
      rw [hri, hri', add_sub_cancel])⟩, ⟨Iso.refl m⟩⟩
  · intro p q hp hq f
    rw [← Category.id_comp f, ← hp, ← hnat f, hq, comp_zero]
  · intro p q hp hq f
    rw [← Category.comp_id f, ← hp, hnat f, hq, zero_comp]

/-- A nonzero bimodule category on which the idempotent transformations of the identity are zero
or the identity is indecomposable. -/
theorem isIndecomposable_of_idem (h0 : ∃ m : M.carrier, ¬ IsZero m)
    (h : ∀ η : 𝟙 M ⟶ 𝟙 M, (∀ m : M.carrier, η.1.app m ≫ η.1.app m = η.1.app m) →
      (∀ m : M.carrier, η.1.app m = 0) ∨ ∀ m : M.carrier, η.1.app m = 𝟙 m) :
    M.IsIndecomposable := by
  refine ⟨h0, fun P Q hPl hPr hQl hQr hdec hPQ hQP => ?_⟩
  choose p q b hp hq hb hiso using hdec
  let φ : ∀ m, m ≅ (b m).pt := fun m => (hiso m).some
  let t : ∀ m : M.carrier, m ⟶ m := fun m =>
    (φ m).hom ≫ (b m).fst ≫ (b m).inl ≫ (φ m).inv
  have htot : ∀ m, (b m).fst ≫ (b m).inl + (b m).snd ≫ (b m).inr = 𝟙 (b m).pt :=
    fun m => IsBilimit.binary_total (hb m).some
  have hP : ∀ {x m : M.carrier}, P x → ∀ f : x ⟶ m, f ≫ t m = f := fun {x m} hx f => by
    have h1 : f ≫ (φ m).hom ≫ (b m).snd = 0 := hPQ x (q m) hx (hq m) _
    have h2 : f ≫ (φ m).hom ≫ ((b m).fst ≫ (b m).inl + (b m).snd ≫ (b m).inr) ≫ (φ m).inv =
        f := by rw [htot, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc] at h2
    rw [reassoc_of% h1, zero_comp, add_zero] at h2
    exact h2
  have hQ : ∀ {x m : M.carrier}, Q x → ∀ f : x ⟶ m, f ≫ t m = 0 := fun {x m} hx f => by
    have h1 : f ≫ (φ m).hom ≫ (b m).fst = 0 := hQP (p m) x (hp m) hx _
    simp only [t]
    rw [reassoc_of% h1, zero_comp]
  have hext : ∀ {m m' : M.carrier} (f g : m ⟶ m'),
      (b m).inl ≫ (φ m).inv ≫ f = (b m).inl ≫ (φ m).inv ≫ g →
      (b m).inr ≫ (φ m).inv ≫ f = (b m).inr ≫ (φ m).inv ≫ g → f = g := by
    intro m m' f g h₁ h₂
    rw [← cancel_epi (φ m).inv]
    exact BinaryCofan.IsColimit.hom_ext (hb m).some.isColimit h₁ h₂
  have hnat : ∀ {m m' : M.carrier} (g : m ⟶ m'), g ≫ t m' = t m ≫ g := fun {m m'} g => by
    refine hext _ _ ?_ ?_
    · rw [← Category.assoc (φ m).inv, ← Category.assoc (b m).inl, hP (hp m)]
      simp [t]
    · rw [← Category.assoc (φ m).inv, ← Category.assoc (b m).inr, hQ (hq m)]
      simp [t]
  have hl : ∀ (c : C.carrier) (m : M.carrier), c ⊴ₗ t m = t (c ⊙ₗ m) := fun c m => by
    obtain ⟨hc, -, -⟩ := M.leftAction_bilinear.1 c
    let L := (MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c
    have h₁ : L.map (φ m).hom ≫
        (L.map (b m).fst ≫ L.map (b m).inl + L.map (b m).snd ≫ L.map (b m).inr) ≫
          L.map (φ m).inv = 𝟙 _ := by
      rw [← L.map_comp, ← L.map_comp, ← L.map_add, htot, ← L.map_comp, ← L.map_comp,
        Category.id_comp, Iso.hom_inv_id, L.map_id]
    change L.map (t m) = t (L.obj m)
    rw [← Category.id_comp (t (L.obj m)), ← h₁]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    have e₁ : L.map (b m).inl ≫ L.map (φ m).inv ≫ t (L.obj m) =
        L.map (b m).inl ≫ L.map (φ m).inv := by
      exact (Category.assoc _ _ _).symm.trans (hP (hPl c _ (hp m)) _)
    have e₂ : L.map (b m).inr ≫ L.map (φ m).inv ≫ t (L.obj m) = 0 := by
      exact (Category.assoc _ _ _).symm.trans (hQ (hQl c _ (hq m)) _)
    rw [e₁, e₂]
    simp [t]
  have hr : ∀ (m : M.carrier) (d : D.carrier), t m ⊵ᵣ d = t (m ⊙ᵣ d) := fun m d => by
    obtain ⟨hd, -, -⟩ := M.rightAction_bilinear.1 d
    let L := (MonoidalRightAction.curriedAction D.carrier M.carrier).obj d
    have h₁ : L.map (φ m).hom ≫
        (L.map (b m).fst ≫ L.map (b m).inl + L.map (b m).snd ≫ L.map (b m).inr) ≫
          L.map (φ m).inv = 𝟙 _ := by
      rw [← L.map_comp, ← L.map_comp, ← L.map_add, htot, ← L.map_comp, ← L.map_comp,
        Category.id_comp, Iso.hom_inv_id, L.map_id]
    change L.map (t m) = t (L.obj m)
    rw [← Category.id_comp (t (L.obj m)), ← h₁]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    have e₁ : L.map (b m).inl ≫ L.map (φ m).inv ≫ t (L.obj m) =
        L.map (b m).inl ≫ L.map (φ m).inv := by
      exact (Category.assoc _ _ _).symm.trans (hP (hPr _ d (hp m)) _)
    have e₂ : L.map (b m).inr ≫ L.map (φ m).inv ≫ t (L.obj m) = 0 := by
      exact (Category.assoc _ _ _).symm.trans (hQ (hQr _ d (hq m)) _)
    rw [e₁, e₂]
    simp [t]
  let η : 𝟙 M ⟶ 𝟙 M := ⟨{ app := t, naturality := fun m m' g => hnat g }, by
    refine ⟨fun c m => ?_, fun m d => ?_⟩
    · change 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ t m = t (c ⊙ₗ m) ≫ 𝟙 (c ⊙ₗ m)
      rw [Category.id_comp, Category.comp_id, hl]
    · change 𝟙 (m ⊙ᵣ d) ≫ t m ⊵ᵣ d = t (m ⊙ᵣ d) ≫ 𝟙 (m ⊙ᵣ d)
      rw [Category.id_comp, Category.comp_id, hr]⟩
  rcases h η (fun m => by
      change t m ≫ t m = t m
      simp [t]) with h' | h'
  · refine Or.inl fun m hm => (IsZero.iff_id_eq_zero m).2 ?_
    exact (hP hm (𝟙 m)).symm.trans ((Category.id_comp _).trans (h' m))
  · refine Or.inr fun m hm => (IsZero.iff_id_eq_zero m).2 ?_
    exact (h' m).symm.trans ((Category.id_comp _).symm.trans (hQ hm (𝟙 m)))

end FinBimodCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C D : FinTensorCat.{w, v, v} k}
  [IsSemisimple C.carrier] [IsSemisimple D.carrier]

/-- The bimodule endofunctors of a semisimple indecomposable bimodule category form a fusion
category. -/
theorem FinBimodCat.IsIndecomposable.isFusion_oppositeEndCat {M : FinBimodCat k C D}
    [IsSemisimple M.carrier] (hM : M.IsIndecomposable) : IsFusion k M.oppositeEndCat := by
  have := M.isMultifusion_oppositeEndCat
  obtain ⟨m, hm⟩ := hM.1
  have h0 : ¬ IsZero (𝟙_ M.oppositeEndCat) := fun h => hm ((IsZero.iff_id_eq_zero m).2
    (congrArg (fun η : 𝟙 M ⟶ 𝟙 M => η.1.app m) (h.eq_of_src (𝟙 _) 0)))
  have h1 : Simple (𝟙_ M.oppositeEndCat) := by
    by_contra hn
    obtain ⟨c, d, hcd⟩ := exists_unitComponent_idem_ne k h0 hn
    have key : ∀ e : UnitComponent M.oppositeEndCat, e.idem = 𝟙 _ := fun e => by
      rcases hM.idem_eq (e.idem : 𝟙 M ⟶ 𝟙 M) (fun m =>
        congrArg (fun η : 𝟙 M ⟶ 𝟙 M => η.1.app m) e.idem_comp_idem) with h | h
      · exact absurd (BimoduleFunctor.hom_ext (NatTrans.ext (funext h))) e.idem_ne_zero
      · exact BimoduleFunctor.hom_ext (NatTrans.ext (funext h))
    exact hcd ((key c).trans (key d).symm)
  exact { M.isMultifusion_oppositeEndCat with
    unit_end := IsLocallyFinite.bijective_algebraMap_end k _ }

end TensorCat
