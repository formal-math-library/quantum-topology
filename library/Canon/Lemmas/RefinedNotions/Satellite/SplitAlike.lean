/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Functors to vector spaces that split in the same way

Let a family of objects `X n` of a category have idempotents `e n`, and let two functors to vector
spaces see the images of these idempotents as simple and pairwise different, and every `X n` as the
sum of the image of `e n` and of images of earlier ones.  Then the functors are isomorphic on the
objects `X n` and all maps between them as soon as their values there have equal dimensions.

## Main definitions

* `RefinedNotions.SplitAlike`: two functors that split a family of objects in the same way.

## Main results

* `RefinedNotions.SplitAlike.exists_natural`: **equal dimensions give an isomorphism**.
-/

open CategoryTheory Module

noncomputable section

universe v u

namespace RefinedNotions

variable {k : Type} [Field k] {D : Type u} [Category.{v} D] {I : Type} [Preorder I]

/-- Both functors see the images of the idempotents `e n` as simple and pairwise different, and
each object `X n` as the sum of its own image and of earlier ones. -/
structure SplitAlike (X : I → D) (e : ∀ n, X n ⟶ X n) (F G : D ⥤ ModuleCat.{0} k) : Prop where
  /-- The endomorphisms `e n` are idempotent. -/
  idem : ∀ n, e n ≫ e n = e n
  /-- There are no maps between two images. -/
  hom_ne : ∀ n m (f : X n ⟶ X m), n ≠ m → F.map (e n ≫ f ≫ e m) = 0 ∧ G.map (e n ≫ f ≫ e m) = 0
  /-- The endomorphisms of an image are multiples of one. -/
  hom_eq : ∀ n (f : X n ⟶ X n), ∃ c : k, F.map (e n ≫ f ≫ e n) = c • F.map (e n) ∧
    G.map (e n ≫ f ≫ e n) = c • G.map (e n)
  /-- An object is the sum of its image and of earlier images. -/
  exists_sum : ∀ n, ∃ (J : Type) (_ : Fintype J) (l : J → I) (a : ∀ x, X n ⟶ X (l x))
    (b : ∀ x, X (l x) ⟶ X n), (∀ x, l x < n) ∧ (∀ x, a x ≫ e (l x) = a x) ∧
      (∀ x, e (l x) ≫ b x = b x) ∧ F.map (e n) + ∑ x, F.map (a x ≫ b x) = 𝟙 _ ∧
        G.map (e n) + ∑ x, G.map (a x ≫ b x) = 𝟙 _

/-- Two idempotents of the same trace have isomorphic images. -/
theorem exists_comp_eq [CharZero k] {V W : ModuleCat.{0} k} [FiniteDimensional k V]
    [FiniteDimensional k W] {p : V ⟶ V} {q : W ⟶ W} (hp : p ≫ p = p) (hq : q ≫ q = q)
    (h : LinearMap.trace k V p.hom = LinearMap.trace k W q.hom) :
    ∃ (φ : V ⟶ W) (ψ : W ⟶ V), p ≫ φ = φ ∧ φ ≫ q = φ ∧ q ≫ ψ = ψ ∧ ψ ≫ p = ψ ∧
      φ ≫ ψ = p ∧ ψ ≫ φ = q := by
  have hp' : ∀ v, p.hom (p.hom v) = p.hom v := fun v => congr($hp v)
  have hq' : ∀ v, q.hom (q.hom v) = q.hom v := fun v => congr($hq v)
  have pp : LinearMap.IsProj (LinearMap.range p.hom) p.hom :=
    ⟨fun v => ⟨v, rfl⟩, by rintro _ ⟨v, rfl⟩; exact hp' v⟩
  have qq : LinearMap.IsProj (LinearMap.range q.hom) q.hom :=
    ⟨fun v => ⟨v, rfl⟩, by rintro _ ⟨v, rfl⟩; exact hq' v⟩
  rw [pp.trace, qq.trace, Nat.cast_inj] at h
  let E := LinearEquiv.ofFinrankEq _ _ h
  have fp : ∀ x : LinearMap.range p.hom, p.hom.rangeRestrict x = x := fun x =>
    Subtype.ext (pp.map_id _ x.2)
  have fq : ∀ x : LinearMap.range q.hom, q.hom.rangeRestrict x = x := fun x =>
    Subtype.ext (qq.map_id _ x.2)
  have gp : ∀ v, p.hom.rangeRestrict (p.hom v) = p.hom.rangeRestrict v := fun v =>
    Subtype.ext (hp' v)
  have gq : ∀ v, q.hom.rangeRestrict (q.hom v) = q.hom.rangeRestrict v := fun v =>
    Subtype.ext (hq' v)
  refine ⟨ModuleCat.ofHom ((LinearMap.range q.hom).subtype ∘ₗ E.toLinearMap ∘ₗ p.hom.rangeRestrict),
    ModuleCat.ofHom ((LinearMap.range p.hom).subtype ∘ₗ E.symm.toLinearMap ∘ₗ
      q.hom.rangeRestrict), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext v
  · exact congrArg (fun x => (E x : W)) (gp v)
  · exact congrArg Subtype.val (fq (E (p.hom.rangeRestrict v)))
  · exact congrArg (fun x => (E.symm x : V)) (gq v)
  · exact congrArg Subtype.val (fp (E.symm (q.hom.rangeRestrict v)))
  · exact congrArg Subtype.val ((congrArg E.symm (fq _)).trans (E.symm_apply_apply _))
  · exact congrArg Subtype.val ((congrArg E (fp _)).trans (E.apply_symm_apply _))

namespace SplitAlike

variable {X : I → D} {e : ∀ n, X n ⟶ X n} {F G : D ⥤ ModuleCat.{0} k}

/-- The two functors may be exchanged. -/
theorem symm (h : SplitAlike X e F G) : SplitAlike X e G F where
  idem := h.idem
  hom_ne n m f hnm := (h.hom_ne n m f hnm).symm
  hom_eq n f := (h.hom_eq n f).imp fun _ => And.symm
  exists_sum n := by
    obtain ⟨J, i, l, a, b, hl, ha, hb, h₁, h₂⟩ := h.exists_sum n
    exact ⟨J, i, l, a, b, hl, ha, hb, h₂, h₁⟩

/-- A functor may be compared with itself. -/
theorem refl (h : SplitAlike X e F G) : SplitAlike X e F F where
  idem := h.idem
  hom_ne n m f hnm := ⟨(h.hom_ne n m f hnm).1, (h.hom_ne n m f hnm).1⟩
  hom_eq n f := (h.hom_eq n f).imp fun _ h => ⟨h.1, h.1⟩
  exists_sum n := by
    obtain ⟨J, i, l, a, b, hl, ha, hb, h₁, -⟩ := h.exists_sum n
    exact ⟨J, i, l, a, b, hl, ha, hb, h₁, h₁⟩

/-- An object as the sum of its image and of earlier images, without preference. -/
theorem exists_pieces (h : SplitAlike X e F G) (n : I) :
    ∃ (J : Type) (_ : Fintype J) (l : J → I) (a : ∀ x, X n ⟶ X (l x)) (b : ∀ x, X (l x) ⟶ X n),
      (∀ x, a x ≫ e (l x) = a x) ∧ (∀ x, e (l x) ≫ b x = b x) ∧
        ∑ x, F.map (a x ≫ b x) = 𝟙 _ ∧ ∑ x, G.map (a x ≫ b x) = 𝟙 _ := by
  obtain ⟨J, _, l, a, b, -, ha, hb, hF, hG⟩ := h.exists_sum n
  refine ⟨Option J, inferInstance, fun x => x.elim n l,
    fun x => match x with | none => e n | some x => a x,
    fun x => match x with | none => e n | some x => b x, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · cases x
    exacts [h.idem _, ha _]
  · cases x
    exacts [h.idem _, hb _]
  · rw [Fintype.sum_option, ← hF]
    exact congrArg (F.map · + _) (h.idem n)
  · rw [Fintype.sum_option, ← hG]
    exact congrArg (G.map · + _) (h.idem n)

/-- Maps that agree on the images agree, if they are natural. -/
theorem eq_of_natural (h : SplitAlike X e F G) {θ θ' : ∀ n, F.obj (X n) ⟶ G.obj (X n)}
    (hθ : ∀ n m (f : X n ⟶ X m), F.map f ≫ θ m = θ n ≫ G.map f)
    (hθ' : ∀ n m (f : X n ⟶ X m), F.map f ≫ θ' m = θ' n ≫ G.map f)
    (he : ∀ n, F.map (e n) ≫ θ n = F.map (e n) ≫ θ' n) : θ = θ' := by
  funext n
  obtain ⟨J, _, l, a, b, ha, -, hF, -⟩ := h.exists_pieces n
  rw [← Category.id_comp (θ n), ← Category.id_comp (θ' n), ← hF, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [F.map_comp, Category.assoc, Category.assoc, hθ, hθ', ← ha x, F.map_comp, Category.assoc,
    Category.assoc, ← Category.assoc (F.map (e _)), he, Category.assoc]

/-- Maps of the images extend to all maps. -/
theorem exists_extension (h : SplitAlike X e F G) {φ : ∀ n, F.obj (X n) ⟶ G.obj (X n)}
    (hF : ∀ n, F.map (e n) ≫ φ n = φ n) (hG : ∀ n, φ n ≫ G.map (e n) = φ n) :
    ∃ θ : ∀ n, F.obj (X n) ⟶ G.obj (X n),
      (∀ n m (f : X n ⟶ X m), F.map f ≫ θ m = θ n ≫ G.map f) ∧
        ∀ n, F.map (e n) ≫ θ n = φ n := by
  have key : ∀ n m (f : X n ⟶ X m), e n ≫ f = f → f ≫ e m = f →
      F.map f ≫ φ m = φ n ≫ G.map f := by
    intro n m f hn hm
    rw [← hm, ← hn, Category.assoc]
    rcases eq_or_ne n m with rfl | hnm
    · obtain ⟨c, h₁, h₂⟩ := h.hom_eq n f
      rw [h₁, h₂, Linear.smul_comp, Linear.comp_smul, hF, hG]
    · obtain ⟨h₁, h₂⟩ := h.hom_ne n m f hnm
      rw [h₁, h₂, Limits.zero_comp, Limits.comp_zero]
  choose J _ l a b ha hb h₁ h₂ using h.exists_pieces
  have hnat : ∀ n m (f : X n ⟶ X m), F.map f ≫ (∑ y, F.map (a m y) ≫ φ (l m y) ≫ G.map (b m y)) =
      (∑ x, F.map (a n x) ≫ φ (l n x) ≫ G.map (b n x)) ≫ G.map f := by
    intro n m f
    have hxy : ∀ x y, F.map (a n x) ≫ F.map (b n x ≫ f ≫ a m y) ≫ φ (l m y) ≫ G.map (b m y) =
        F.map (a n x) ≫ φ (l n x) ≫ G.map (b n x ≫ f ≫ a m y) ≫ G.map (b m y) := fun x y => by
      rw [← Category.assoc (F.map (b n x ≫ f ≫ a m y)), key _ _ _ (by
        rw [← Category.assoc, hb]) (by rw [Category.assoc, Category.assoc, ha]), Category.assoc]
    calc F.map f ≫ (∑ y, F.map (a m y) ≫ φ (l m y) ≫ G.map (b m y))
        = (∑ x, F.map (a n x ≫ b n x)) ≫ F.map f ≫
            (∑ y, F.map (a m y) ≫ φ (l m y) ≫ G.map (b m y)) := by
          rw [h₁ n, Category.id_comp]
      _ = ∑ x, ∑ y, F.map (a n x) ≫ F.map (b n x ≫ f ≫ a m y) ≫ φ (l m y) ≫ G.map (b m y) := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, F.map_comp, Category.assoc]
          exact Finset.sum_comm
      _ = ∑ x, ∑ y, F.map (a n x) ≫ φ (l n x) ≫ G.map (b n x ≫ f ≫ a m y) ≫ G.map (b m y) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hxy x y
      _ = (∑ x, F.map (a n x) ≫ φ (l n x) ≫ G.map (b n x)) ≫ G.map f ≫
            (∑ y, G.map (a m y ≫ b m y)) := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, G.map_comp, Category.assoc]
          exact Finset.sum_comm
      _ = _ := by rw [h₂ m, Category.comp_id]
  refine ⟨_, hnat, fun n => ?_⟩
  calc F.map (e n) ≫ (∑ y, F.map (a n y) ≫ φ (l n y) ≫ G.map (b n y))
      = ∑ y, F.map (e n ≫ a n y) ≫ φ (l n y) ≫ G.map (b n y) := by
        simp only [Preadditive.comp_sum, F.map_comp, Category.assoc]
    _ = ∑ y, φ n ≫ G.map (e n ≫ a n y) ≫ G.map (b n y) :=
        Finset.sum_congr rfl fun y _ => by
          rw [← Category.assoc, key _ _ _ (by rw [← Category.assoc, h.idem]) (by
            rw [Category.assoc, ha]), Category.assoc]
    _ = (φ n ≫ G.map (e n)) ≫ ∑ y, G.map (a n y ≫ b n y) := by
        simp only [Preadditive.comp_sum, G.map_comp, Category.assoc]
    _ = φ n := by rw [h₂, Category.comp_id, hG]

/-- The idempotents have equal traces if the dimensions agree. -/
theorem trace_eq [WellFoundedLT I] (h : SplitAlike X e F G)
    [∀ n, FiniteDimensional k (F.obj (X n))] [∀ n, FiniteDimensional k (G.obj (X n))]
    (hd : ∀ n, finrank k (F.obj (X n)) = finrank k (G.obj (X n))) (n : I) :
    LinearMap.trace k _ (F.map (e n)).hom = LinearMap.trace k _ (G.map (e n)).hom := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    obtain ⟨J, _, l, a, b, hl, ha, hb, hF, hG⟩ := h.exists_sum n
    have hF' := congrArg (fun f => LinearMap.trace k _ f.hom) hF
    have hG' := congrArg (fun f => LinearMap.trace k _ f.hom) hG
    have hx : ∀ x, LinearMap.trace k _ (F.map (a x ≫ b x)).hom =
        LinearMap.trace k _ (G.map (a x ≫ b x)).hom := fun x => by
      obtain ⟨c, h₁, h₂⟩ := h.hom_eq (l x) (b x ≫ a x)
      rw [Category.assoc, ha, ← Category.assoc, hb] at h₁ h₂
      have hc : ∀ (H : D ⥤ ModuleCat.{0} k) [∀ n, FiniteDimensional k (H.obj (X n))],
          LinearMap.trace k _ (H.map (a x ≫ b x)).hom =
            LinearMap.trace k _ (H.map (b x ≫ a x)).hom := fun H _ => by
        rw [H.map_comp, H.map_comp]
        exact LinearMap.trace_comp_comm' _ _
      rw [hc, hc, h₁, h₂, ModuleCat.hom_smul, ModuleCat.hom_smul, map_smul, map_smul, ih _ (hl x)]
    simp only [ModuleCat.hom_add, ModuleCat.hom_sum, map_add, map_sum, ModuleCat.hom_id,
      LinearMap.trace_id, hx] at hF' hG'
    rw [hd n] at hF'
    exact add_right_cancel (hF'.trans hG'.symm)

/-- **Equal dimensions give an isomorphism** of two functors that split alike. -/
theorem exists_natural [CharZero k] [WellFoundedLT I] (h : SplitAlike X e F G)
    [∀ n, FiniteDimensional k (F.obj (X n))] [∀ n, FiniteDimensional k (G.obj (X n))]
    (hd : ∀ n, finrank k (F.obj (X n)) = finrank k (G.obj (X n))) :
    ∃ θ : ∀ n, F.obj (X n) ≅ G.obj (X n),
      ∀ n m (f : X n ⟶ X m), F.map f ≫ (θ m).hom = (θ n).hom ≫ G.map f := by
  have hidF : ∀ n, F.map (e n) ≫ F.map (e n) = F.map (e n) := fun n => by
    rw [← F.map_comp, h.idem]
  have hidG : ∀ n, G.map (e n) ≫ G.map (e n) = G.map (e n) := fun n => by
    rw [← G.map_comp, h.idem]
  choose φ ψ h₁ h₂ h₃ h₄ h₅ h₆ using fun n =>
    exists_comp_eq (hidF n) (hidG n) (h.trace_eq hd n)
  obtain ⟨θ, hθ, hθe⟩ := h.exists_extension h₁ h₂
  obtain ⟨θ', hθ', hθe'⟩ := h.symm.exists_extension h₃ h₄
  have e₁ : (fun n => θ n ≫ θ' n) = fun n => 𝟙 (F.obj (X n)) := by
    refine h.refl.eq_of_natural (fun n m f => ?_) (fun n m f => ?_) fun n => ?_
    · rw [← Category.assoc, hθ, Category.assoc, hθ', Category.assoc]
    · rw [Category.comp_id, Category.id_comp]
    · rw [← Category.assoc, hθe, ← h₂, Category.assoc, hθe', h₅, Category.comp_id]
  have e₂ : (fun n => θ' n ≫ θ n) = fun n => 𝟙 (G.obj (X n)) := by
    refine h.symm.refl.eq_of_natural (fun n m f => ?_) (fun n m f => ?_) fun n => ?_
    · rw [← Category.assoc, hθ', Category.assoc, hθ, Category.assoc]
    · rw [Category.comp_id, Category.id_comp]
    · rw [← Category.assoc, hθe', ← h₄, Category.assoc, hθe, h₆, Category.comp_id]
  exact ⟨fun n => ⟨θ n, θ' n, congrFun e₁ n, congrFun e₂ n⟩, hθ⟩

end SplitAlike

end RefinedNotions
