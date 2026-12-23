/-
Relative spherical categories by basic data with a pair of some indices and their dimensions.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.SphericalBasicData
import Canon.Lemmas.FurtherTheory.RelativeModular.TrivalentTheta
import Canon.Lemmas.ModifiedTrace.Pairwise.RelativeSpherical

/-!
# Relative spherical categories by a pair of indices and dimensions

A relative spherical category is described by its generic simple objects with a modified dimension.
When those isomorphic to their duals have the Frobenius–Schur indicator `1`, it may as well be given
by basic data on any family of simple objects, of which only some, the
indices `I₀`, carry a number. These numbers are compared along trivalent graphs coloured by the
whole family, cut at edges with colours in `I₀`, and the indices of generic degree belong to `I₀`.

## Main results

* `RelativeModular.isRelativeSpherical_iff_exists_indexedPair`: both descriptions agree.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₁ w v u

namespace RelativeModular

open FurtherTheory ModifiedTrace PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The law for the graph with two vertices passes to isomorphic colours. -/
theorem cut_eq_cut_of_iso {A : ObjectProperty C}
    (h : ∀ V W S : C, A V → A W → A S → ∀ (f : V ⊗ W ⟶ S) (g : S ⟶ V ⊗ W) (a b c : k),
      ptrRight W (f ≫ g) = a • 𝟙 V → ptrLeft V (f ≫ g) = b • 𝟙 W → g ≫ f = c • 𝟙 S →
        d V * a = d S * c ∧ d W * b = d S * c)
    {V W S V' W' S' : C} (hV : A V') (hW : A W') (hS : A S') (v : V ≅ V') (w : W ≅ W')
    (s : S ≅ S') (f : V ⊗ W ⟶ S) (g : S ⟶ V ⊗ W) {a b c : k} (ha : ptrRight W (f ≫ g) = a • 𝟙 V)
    (hb : ptrLeft V (f ≫ g) = b • 𝟙 W) (hc : g ≫ f = c • 𝟙 S) :
    d V' * a = d S' * c ∧ d W' * b = d S' * c := by
  refine h V' W' S' hV hW hS ((v.inv ⊗ₘ w.inv) ≫ f ≫ s.hom) (s.inv ≫ g ≫ (v.hom ⊗ₘ w.hom)) a b c
    ?_ ?_ ?_
  · have h' : ((v.inv ⊗ₘ w.inv) ≫ f ≫ s.hom) ≫ s.inv ≫ g ≫ (v.hom ⊗ₘ w.hom) =
        V' ◁ w.inv ≫ (v.inv ▷ W ≫ (f ≫ g) ≫ v.hom ▷ W) ≫ V' ◁ w.hom := by
      rw [tensorHom_def' v.inv, tensorHom_def v.hom]
      simp
    rw [h', ptrRight_cyclic, Category.assoc, ← whiskerLeft_comp, w.hom_inv_id, whiskerLeft_id,
      Category.comp_id, ptrRight_natural, ha]
    simp
  · have h' : ((v.inv ⊗ₘ w.inv) ≫ f ≫ s.hom) ≫ s.inv ≫ g ≫ (v.hom ⊗ₘ w.hom) =
        v.inv ▷ W' ≫ (V ◁ w.inv ≫ (f ≫ g) ≫ V ◁ w.hom) ≫ v.hom ▷ W' := by
      rw [tensorHom_def v.inv, tensorHom_def' v.hom]
      simp
    rw [h', ptrLeft_cyclic, Category.assoc, ← comp_whiskerRight, v.hom_inv_id, id_whiskerRight,
      Category.comp_id, ptrLeft_natural, hb]
    simp
  · rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc, v.hom_inv_id, w.hom_inv_id,
      id_tensorHom_id, Category.id_comp, reassoc_of% hc]
    simp

/-- **Relative spherical categories by basic data with a pair `(I₀, d₀)`.**  A graded category is
relative spherical for `d`, with the Frobenius–Schur indicator `1` on the generic simple objects
isomorphic to their duals, exactly when there are basic data `V i` and numbers `d₀ i` on a set `I₀`
of indices, closed under the involution and with the same number at `i` and `i*`, such that

* for a trivalent graph coloured by the `V i` and two points joined in it, on edges with colours
  `i` and `j` in `I₀`, the cuts at these points give the same number `d₀ i * ⟨T⟩ = d₀ j * ⟨T'⟩`;
* for a degree `g` outside `X` finitely many `V i` have the degree `g`, all with indices in `I₀` and
  numbers that are not zero, and every object of degree `g` is a finite direct sum of them;

and `d` has the value `d₀ i` on the generic simple objects isomorphic to `V i`. -/
theorem isRelativeSpherical_iff_exists_indexedPair : (IsRelativeSpherical k 𝒞 X d ∧
    ∀ W, IsGenericSimple k 𝒞 X W → Nonempty (W ≅ (Wᘁ : C)) → FrobeniusSchur.indicator k 2 W = 1) ↔
    IsSimple k (𝟙_ C) ∧ IsSmallSymmetric X ∧ IsGrading 𝒞 ∧ 𝒞 0 (𝟙_ C) ∧
      ∃ (I : Type u) (V : I → C) (D : BasicData k V) (I₀ : Set I) (d₀ : I → k),
        (∀ i ∈ I₀, D.star i ∈ I₀ ∧ d₀ (D.star i) = d₀ i) ∧
        (∀ P P' : MarkedDrawing C, P.IsColouredBy (fun Y => ∃ i, V i = Y) →
          IsTrivalent (P.lower ≫ P.upper) → Relation.EqvGen IsNextPoint P P' →
          ∀ i ∈ I₀, ∀ j ∈ I₀, V i = P.edge.1 → V j = P'.edge.1 →
            d₀ i * endScalar k P.cutEnd = d₀ j * endScalar k P'.cutEnd) ∧
        (∀ g ∉ X, {i | 𝒞 g (V i)}.Finite ∧ (∀ i, 𝒞 g (V i) → i ∈ I₀ ∧ d₀ i ≠ 0) ∧
          ∀ W : C, 𝒞 g W → ∃ (n : ℕ) (s : Fin n → {i | 𝒞 g (V i)}) (b : Bicone fun q => V (s q)),
            b.pt = W ∧ Nonempty b.IsBilimit) ∧
        ∀ W, IsGenericSimple k 𝒞 X W → ∀ i, Nonempty (W ≅ V i) → d W = d₀ i := by
  constructor
  · rintro ⟨h, hν⟩
    obtain ⟨I, V, hV, h0, hI⟩ := h.exists_family
    obtain ⟨D⟩ := h.nonempty_basicData hV (fun W ⟨hs, g, hg, hgW⟩ => by
      obtain ⟨n, s, b, hb, ⟨hl⟩⟩ := (hI g hg).2 W hgW
      obtain ⟨q, ⟨e⟩⟩ := FurtherTheorems.RelativeSpherical.exists_iso_of_isBilimit hs hl hb
      exact ⟨s q, ⟨e⟩, fun j ⟨e'⟩ =>
        BasicData.index_eq_of_iso (fun i => (hV i).1) h0 (e'.symm ≪≫ e)⟩) fun i => hν _ (hV i)
    have hT := h.isTrivalentAmbidextrous
    refine ⟨h.unit_simple, h.small, h.grading, h.unit_mem, I, V, D, Set.univ, fun i => d (V i),
      fun i _ => ⟨Set.mem_univ _, ?_⟩, fun P P' hP _ hPP' i _ j _ hi hj => ?_,
      fun g hg => ⟨(hI g hg).1, fun i hi => ⟨Set.mem_univ _, h.dim_ne_zero _ (hV i)⟩, (hI g hg).2⟩,
      fun W hW i ⟨e⟩ => hT.apply_eq_of_iso W _ hW (hV i) e⟩
    · exact (hT.apply_eq_of_iso _ _ (hV _) (hT.rightDual_mem _ (hV i))
        (D.iso (D.star i) i (D.star_star i))).trans (hT.apply_rightDual _ (hV i))
    · have h' := hT.cutValue_eq (P := P) (P' := P') (fun r f g hfg e he => ?_) hPP'
      · rwa [MarkedDrawing.cutValue, MarkedDrawing.cutValue, ← hi, ← hj] at h'
      · obtain ⟨i, hi⟩ := hP r f g hfg e he
        exact hi ▸ hV i
  · rintro ⟨h1, hX, h𝒞, h0, I, V, D, I₀, d₀, hstar, hlaw, hI, hd⟩
    -- the objects of generic degree
    let A : ObjectProperty C := fun Y => ∃ i, V i = Y ∧ IsGenericSimple k 𝒞 X (V i)
    have hrep : ∀ W, IsGenericSimple k 𝒞 X W → ∃ i, IsGenericSimple k 𝒞 X (V i) ∧
        Nonempty (W ≅ V i) := by
      rintro W ⟨hs, g, hg, hgW⟩
      obtain ⟨n, s, b, hb, ⟨hl⟩⟩ := (hI g hg).2.2 W hgW
      obtain ⟨q, e⟩ := FurtherTheorems.RelativeSpherical.exists_iso_of_isBilimit hs hl hb
      exact ⟨s q, ⟨D.isSimple _, g, hg, (s q).2⟩, e⟩
    have hmem : ∀ i, IsGenericSimple k 𝒞 X (V i) → i ∈ I₀ ∧ d₀ i ≠ 0 ∧ d (V i) = d₀ i := by
      rintro i ⟨hs, g, hg, hgi⟩
      exact ⟨((hI g hg).2.1 i hgi).1, ((hI g hg).2.1 i hgi).2, hd _ ⟨hs, g, hg, hgi⟩ i ⟨Iso.refl _⟩⟩
    -- the law for the objects of the family
    have hcut : ∀ Y Z T : C, A Y → A Z → A T → ∀ (f : Y ⊗ Z ⟶ T) (g : T ⟶ Y ⊗ Z) (a b c : k),
        ptrRight Z (f ≫ g) = a • 𝟙 Y → ptrLeft Y (f ≫ g) = b • 𝟙 Z → g ≫ f = c • 𝟙 T →
          d Y * a = d T * c ∧ d Z * b = d T * c := by
      intro Y Z T hY hZ hT f g a b c
      refine cut_eq_cut_of_forall_trivalent (A := A) ?_ ?_ (fun P P' hP hP3 hPP' => ?_) hY hZ hT f g
      · rintro _ ⟨i, rfl, hi⟩
        exact hi.1
      · rintro _ ⟨i, rfl, hi⟩
        exact isSimple_rightDual_of_isSimple hi.1
      · have hPP : P.lower ≫ P.upper = P'.lower ≫ P'.upper :=
          congrArg (Quot.lift (fun P : MarkedDrawing C => P.lower ≫ P.upper)
            fun _ _ h => h.lower_comp_upper) (Quot.eqvGen_sound hPP')
        obtain ⟨i, hi, hgi⟩ := hP _ P.lower P.upper rfl P.edge (by simp)
        obtain ⟨j, hj, hgj⟩ := hP _ P'.lower P'.upper hPP.symm P'.edge (by simp)
        rw [MarkedDrawing.cutValue, MarkedDrawing.cutValue, ← hi, ← hj, (hmem i hgi).2.2,
          (hmem j hgj).2.2]
        exact hlaw P P' (fun r f g hfg e he => (hP r f g hfg e he).imp fun _ h => h.1) hP3 hPP' i
          (hmem i hgi).1 j (hmem j hgj).1 hi hj
    refine ⟨⟨h1, hX, h𝒞, h0, ⟨{i | IsGenericSimple k 𝒞 X (V i)}, fun i => V i, fun i => i.2,
      fun i j hij => D.hom_eq_zero i j fun h => hij (Subtype.ext h),
      fun g hg => ⟨?_, fun W hW => ?_⟩⟩, ⟨fun _ hV => hV.1,
        fun _ hV => hV.rightDual hX h𝒞, fun W hW => ?_, fun W W' hW hW' e => ?_,
        fun Y Z T hY hZ hT f g a b c ha hb hc => ?_⟩, fun W hW => ?_⟩, fun W hW ⟨u⟩ => ?_⟩
    · exact Set.Finite.preimage (f := Subtype.val) Subtype.val_injective.injOn (hI g hg).1
    · obtain ⟨n, s, b, hb⟩ := (hI g hg).2.2 W hW
      exact ⟨n, fun q => ⟨⟨s q, D.isSimple _, g, hg, (s q).2⟩, (s q).2⟩, b, hb⟩
    · obtain ⟨i, hi, ⟨e⟩⟩ := hrep W hW
      have e' : (Wᘁ : C) ≅ ((V i)ᘁ : C) := ⟨rightAdjointMate e.inv, rightAdjointMate e.hom,
        by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id],
        by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]⟩
      rw [hd _ (hW.rightDual hX h𝒞) (D.star i) ⟨e' ≪≫ (D.iso _ i (D.star_star i)).symm⟩,
        (hstar i (hmem i hi).1).2, hd W hW i ⟨e⟩]
    · obtain ⟨i, hi, ⟨e'⟩⟩ := hrep W hW
      rw [hd W hW i ⟨e'⟩, hd W' hW' i ⟨e.symm ≪≫ e'⟩]
    · rw [partialTracePlus_eq_ptrRight] at ha
      rw [partialTraceMinus_eq_ptrLeft] at hb
      obtain ⟨i, hi, ⟨v⟩⟩ := hrep Y hY
      obtain ⟨j, hj, ⟨w⟩⟩ := hrep Z hZ
      obtain ⟨l, hl, ⟨t⟩⟩ := hrep T hT
      have h := cut_eq_cut_of_iso hcut ⟨i, rfl, hi⟩ ⟨j, rfl, hj⟩ ⟨l, rfl, hl⟩ v w t f g ha hb hc
      rwa [(hmem i hi).2.2, (hmem j hj).2.2, (hmem l hl).2.2, ← hd Y hY i ⟨v⟩, ← hd Z hZ j ⟨w⟩,
        ← hd T hT l ⟨t⟩] at h
    · obtain ⟨i, hi, e⟩ := hrep W hW
      rw [hd W hW i e]
      exact (hmem i hi).2.1
    · obtain ⟨i, -, ⟨e⟩⟩ := hrep W hW
      exact D.indicator_eq_one hW.1 e u

end RelativeModular
