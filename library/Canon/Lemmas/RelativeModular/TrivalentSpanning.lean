/-
Trivalent vertices span the endomorphisms of a product of two generic simple objects.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.RelativeSpherical

/-!
# Trivalent spanning in a relative spherical category

In a relative spherical category with simple objects in all generic degrees and no zero products
of generic simple objects, every endomorphism of `V ⊗ W`, with `V` and `W` generic simple, is a
finite sum of composites of six trivalent vertices all of whose edges are generic simple
(`RelativeModular.IsRelativeSpherical.mem_closure_trivalent`), also when the degree of `V ⊗ W`
is in `X`. Hence an ambidexterity law for all endomorphisms follows from the law for these
composites, whose closures are trivalent graphs
(`RelativeModular.IsRelativeSpherical.ambidextrous_of_trivalent`).

The edge `W` is opened into `A` and `B`, the edge `A` is joined to `V` and gives `S`; the same on
the other side gives `S'`, and the middle is cut through `S'ᘁ ⊗ S`. The degree of `A` is chosen
outside finitely many translates of `X`, so that all these products are semisimple.

Route: decomposition of identities of objects of generic degree and one zigzag.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₁ w v u

namespace RelativeModular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d₀ : C → k}

variable (k) in
/-- An endomorphism of `V ⊗ W` made of six trivalent vertices whose inner edges are generic
simple: `W ⟶ A ⊗ B`, `V ⊗ A ⟶ S`, `S ⟶ S' ⊗ T`, `T ⊗ B ⟶ B'`, `S' ⟶ V ⊗ A'`, `A' ⊗ B' ⟶ W`. -/
def IsTrivalentComposite (𝒞 : G → ObjectProperty C) (X : Set G) {V W : C}
    (F : V ⊗ W ⟶ V ⊗ W) : Prop :=
  ∃ A B A' B' S S' T : C, (∀ U ∈ [A, B, A', B', S, S', T], IsGenericSimple k 𝒞 X U) ∧
    ∃ (ι : W ⟶ A ⊗ B) (p : V ⊗ A ⟶ S) (u : S ⟶ S' ⊗ T) (m : T ⊗ B ⟶ B') (q : S' ⟶ V ⊗ A')
      (π : A' ⊗ B' ⟶ W),
      F = V ◁ ι ≫ (α_ V A B).inv ≫ p ▷ B ≫ u ▷ B ≫ (α_ S' T B).hom ≫ S' ◁ m ≫ q ▷ B' ≫
        (α_ V A' B').hom ≫ V ◁ π

variable (hC : IsRelativeSpherical k 𝒞 X d₀)

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Smallness gives an element whose finitely many given translates are all generic. -/
theorem IsSmallSymmetric.exists_forall_add_notMem (hX : IsSmallSymmetric X) (s : Finset G) :
    ∃ g, ∀ h ∈ s, h + g ∉ X := by
  classical
  obtain ⟨g, hg⟩ := (Set.ne_univ_iff_exists_notMem _).1 (hX.2 (s.image Neg.neg))
  refine ⟨g, fun h hh hmem => hg ?_⟩
  simp only [Finset.set_biUnion_finset_image, Set.mem_iUnion]
  exact ⟨h, hh, h + g, hmem, by simp⟩

include hC in
/-- The identity of an object of generic degree is a sum through generic simple objects of the
same degree. -/
theorem IsRelativeSpherical.exists_sum_eq_id {g : G} {P : C} (hg : g ∉ X) (hP : 𝒞 g P) :
    ∃ (n : ℕ) (S : Fin n → C) (a : ∀ i, P ⟶ S i) (b : ∀ i, S i ⟶ P),
      (∀ i, 𝒞 g (S i) ∧ IsGenericSimple k 𝒞 X (S i)) ∧ ∑ i, a i ≫ b i = 𝟙 P := by
  obtain ⟨n, S, b, rfl, ⟨hb⟩, hS⟩ := hC.generic_semisimple g hg P hP
  exact ⟨n, S, b.π, b.ι, fun i => ⟨(hS i).1, (hS i).2, g, hg, (hS i).1⟩, IsBilimit.total hb⟩

include hC in
/-- A generic simple object of degree `w` is a retract of `A ⊗ B` for a generic simple `A` of any
generic degree `g` with `w - g` generic. -/
theorem IsRelativeSpherical.exists_retract_tensor
    (hsimple : ∀ g, g ∉ X → ∃ V, 𝒞 g V ∧ ModifiedTrace.IsSimple k V)
    (htensor : ∀ V W : C, IsGenericSimple k 𝒞 X V → IsGenericSimple k 𝒞 X W → ¬IsZero (V ⊗ W))
    {w g : G} {W : C} (hw : 𝒞 w W) (hW : IsGenericSimple k 𝒞 X W) (hg : g ∉ X)
    (hwg : -g + w ∉ X) :
    ∃ (A B : C) (ι : W ⟶ A ⊗ B) (π : A ⊗ B ⟶ W), 𝒞 g A ∧ IsGenericSimple k 𝒞 X A ∧
      IsGenericSimple k 𝒞 X B ∧ ι ≫ π = 𝟙 W := by
  obtain ⟨A, hgA, hsA⟩ := hsimple g hg
  have hA : IsGenericSimple k 𝒞 X A := ⟨hsA, g, hg, hgA⟩
  let c : W ⟶ A ⊗ ((Aᘁ : C) ⊗ W) := (λ_ W).inv ≫ η_ A (Aᘁ : C) ▷ W ≫ (α_ _ _ _).hom
  have hc : c ≠ 0 := by
    intro h0
    refine htensor _ _ (hC.isGenericSimple_rightDual hA) hW ((IsZero.iff_id_eq_zero _).2 ?_)
    calc 𝟙 ((Aᘁ : C) ⊗ W)
        = 𝟙 _ ⊗≫ ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ⊗≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ▷ W ⊗≫ 𝟙 _ := by
          rw [ExactPairing.coevaluation_evaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ c ⊗≫ ε_ A (Aᘁ : C) ▷ ((Aᘁ : C) ⊗ W) ⊗≫ 𝟙 _ := by
          dsimp only [c]; monoidal
      _ = 0 := by simp [h0, monoidalComp]
  obtain ⟨n, B, a, b, hB, hab⟩ :=
    hC.exists_sum_eq_id hwg (hC.grading.tensor_mem (hC.grading.rightDual_mem hgA) hw)
  obtain ⟨i, hi⟩ : ∃ i, c ≫ A ◁ a i ≠ 0 := by
    by_contra hn
    push Not at hn
    refine hc ?_
    calc c = c ≫ A ◁ ∑ i, a i ≫ b i := by rw [hab]; simp
      _ = ∑ i, (c ≫ A ◁ a i) ≫ A ◁ b i := by
          simp [whiskerLeft_sum, Preadditive.comp_sum]
      _ = 0 := by simp [hn]
  have hAB : 𝒞 w (A ⊗ B i) := by
    simpa using hC.grading.tensor_mem hgA (hB i).1
  obtain ⟨u, hu, hwu⟩ := hW.2
  have hw' : w ∉ X := by
    by_cases hne : u = w
    · exact hne ▸ hu
    · exact absurd (hC.grading.eq_zero_of_ne hwu hw hne (𝟙 W))
        fun h0 => ModifiedTrace.IsSimple.id_ne_zero hW.1 h0
  obtain ⟨m, T, e, f, hT, hef⟩ := hC.exists_sum_eq_id hw' hAB
  obtain ⟨j, hj⟩ : ∃ j, (c ≫ A ◁ a i) ≫ e j ≠ 0 := by
    by_contra hn
    push Not at hn
    refine hi ?_
    calc c ≫ A ◁ a i = (c ≫ A ◁ a i) ≫ ∑ j, e j ≫ f j := by rw [hef]; simp
      _ = ∑ j, ((c ≫ A ◁ a i) ≫ e j) ≫ f j := by simp [Preadditive.comp_sum]
      _ = 0 := by simp only [hn, zero_comp, Finset.sum_const_zero]
  have := hC.isIso_of_ne_zero hW (hT j).2 _ hj
  exact ⟨A, B i, c ≫ A ◁ a i, e j ≫ inv ((c ≫ A ◁ a i) ≫ e j), hgA, hA, (hB i).2,
    by rw [← Category.assoc, IsIso.hom_inv_id]⟩

include hC in
/-- Every endomorphism of a product of two generic simple objects is a sum of composites of
trivalent vertices with generic simple edges. -/
theorem IsRelativeSpherical.mem_closure_trivalent
    (hsimple : ∀ g, g ∉ X → ∃ V, 𝒞 g V ∧ ModifiedTrace.IsSimple k V)
    (htensor : ∀ V W : C, IsGenericSimple k 𝒞 X V → IsGenericSimple k 𝒞 X W → ¬IsZero (V ⊗ W))
    {V W : C} (hV : IsGenericSimple k 𝒞 X V) (hW : IsGenericSimple k 𝒞 X W)
    (f : V ⊗ W ⟶ V ⊗ W) :
    f ∈ AddSubmonoid.closure {F | IsTrivalentComposite k 𝒞 X F} := by
  classical
  have hneg : ∀ {x : G}, x ∉ X → -x ∉ X := fun hx => hC.small.neg_notMem hx
  obtain ⟨v, -, hv⟩ := hV.2
  obtain ⟨w, -, hw⟩ := hW.2
  obtain ⟨g, hg⟩ := hC.small.exists_forall_add_notMem {0, -w, v}
  obtain ⟨g', hg'⟩ := hC.small.exists_forall_add_notMem {0, -w, v, -g}
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    zero_add] at hg hg'
  obtain ⟨A, B, ι, π, hgA, hA, hB, hιπ⟩ := hC.exists_retract_tensor hsimple htensor hw hW hg.1
    (by simpa [neg_add_rev, add_comm] using hneg hg.2.1)
  obtain ⟨A', B', ι', π', hgA', hA', hB', hιπ'⟩ := hC.exists_retract_tensor hsimple htensor hw hW
    hg'.1 (by simpa [neg_add_rev, add_comm] using hneg hg'.2.1)
  obtain ⟨n, S, p, p', hS, hp⟩ := hC.exists_sum_eq_id hg.2.2 (hC.grading.tensor_mem hv hgA)
  obtain ⟨n', S', q', q, hS', hq⟩ := hC.exists_sum_eq_id hg'.2.2.1 (hC.grading.tensor_mem hv hgA')
  have hdec : f = ∑ i, ∑ j, V ◁ ι ≫ (α_ V A B).inv ≫ p i ▷ B ≫
      (p' i ▷ B ≫ (α_ V A B).hom ≫ V ◁ π ≫ f ≫ V ◁ ι' ≫ (α_ V A' B').inv ≫ q' j ▷ B') ≫
      q j ▷ B' ≫ (α_ V A' B').hom ≫ V ◁ π' := by
    calc f = V ◁ (ι ≫ π) ≫ f ≫ V ◁ (ι' ≫ π') := by simp [hιπ, hιπ']
      _ = V ◁ ι ≫ (α_ V A B).inv ≫ (∑ i, p i ≫ p' i) ▷ B ≫ (α_ V A B).hom ≫ V ◁ π ≫ f ≫
            V ◁ ι' ≫ (α_ V A' B').inv ≫ (∑ j, q' j ≫ q j) ▷ B' ≫ (α_ V A' B').hom ≫ V ◁ π' := by
          simp [hp, hq]
      _ = _ := by
          simp only [sum_whiskerRight, Preadditive.sum_comp,
            Preadditive.comp_sum, comp_whiskerRight, Category.assoc]
          exact Finset.sum_comm
  rw [hdec]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  generalize p' i ▷ B ≫ (α_ V A B).hom ≫ V ◁ π ≫ f ≫ V ◁ ι' ≫ (α_ V A' B').inv ≫ q' j ▷ B' = m
  have hdeg : -(v + g') + (v + g) ∉ X := by
    rw [show -(v + g') + (v + g) = -(-g + g') by abel]
    exact hneg hg'.2.2.2
  obtain ⟨l, T, a, b, hT, hab⟩ := hC.exists_sum_eq_id hdeg
    (hC.grading.tensor_mem (hC.grading.rightDual_mem (hS' j).1) (hS i).1)
  have hm : m = ∑ t, ((λ_ (S i)).inv ≫ η_ (S' j) ((S' j)ᘁ : C) ▷ S i ≫ (α_ _ _ _).hom ≫
      S' j ◁ a t) ▷ B ≫ (α_ (S' j) (T t) B).hom ≫
      S' j ◁ (b t ▷ B ≫ (α_ _ _ _).hom ≫ ((S' j)ᘁ : C) ◁ m ≫ (α_ _ _ _).inv ≫
        ε_ (S' j) ((S' j)ᘁ : C) ▷ B' ≫ (λ_ B').hom) := by
    calc m = m ≫ (𝟙 _ ⊗≫ (η_ (S' j) ((S' j)ᘁ : C) ▷ S' j ⊗≫
          S' j ◁ ε_ (S' j) ((S' j)ᘁ : C)) ▷ B' ⊗≫ 𝟙 _) := by
            rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ m ≫ η_ (S' j) ((S' j)ᘁ : C) ▷ (S' j ⊗ B')) ⊗≫
          S' j ◁ ε_ (S' j) ((S' j)ᘁ : C) ▷ B' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ η_ (S' j) ((S' j)ᘁ : C) ▷ (S i ⊗ B) ⊗≫
          (S' j ◁ (∑ t, a t ≫ b t)) ▷ B ⊗≫ S' j ◁ ((S' j)ᘁ : C) ◁ m ⊗≫
          S' j ◁ ε_ (S' j) ((S' j)ᘁ : C) ▷ B' ⊗≫ 𝟙 _ := by
            rw [whisker_exchange, hab]
            monoidal
      _ = _ := by
            simp only [monoidalComp, whiskerLeft_sum,
              sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
            exact Finset.sum_congr rfl fun t _ => by monoidal
  rw [hm]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  refine sum_mem fun t _ => AddSubmonoid.subset_closure ?_
  refine ⟨A, B, A', B', S i, S' j, T t, ?_, ι, p i, _, _, q j, π', rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hA, hB, hA', hB', (hS i).2, (hS' j).2, (hT t).2⟩

include hC in
/-- Ambidexterity follows from its instances at composites of trivalent vertices, that is from
the independence of the cut for their closures, which are trivalent graphs. -/
theorem IsRelativeSpherical.ambidextrous_of_trivalent
    (hsimple : ∀ g, g ∉ X → ∃ V, 𝒞 g V ∧ ModifiedTrace.IsSimple k V)
    (htensor : ∀ V W : C, IsGenericSimple k 𝒞 X V → IsGenericSimple k 𝒞 X W → ¬IsZero (V ⊗ W))
    {d : C → k}
    (hd : ∀ V W : C, IsGenericSimple k 𝒞 X V → IsGenericSimple k 𝒞 X W →
      ∀ (F : V ⊗ W ⟶ V ⊗ W) (a b : k), IsTrivalentComposite k 𝒞 X F →
        TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso F = a • 𝟙 V →
        TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso F = b • 𝟙 W →
          d V * a = d W * b)
    {V W : C} (hV : IsGenericSimple k 𝒞 X V) (hW : IsGenericSimple k 𝒞 X W)
    (f : V ⊗ W ⟶ V ⊗ W) (a b : k)
    (ha : TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso f = a • 𝟙 V)
    (hb : TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso f = b • 𝟙 W) :
    d V * a = d W * b := by
  induction hC.mem_closure_trivalent hsimple htensor hV hW f
    using AddSubmonoid.closure_induction generalizing a b with
  | mem F hF => exact hd V W hV hW F a b hF ha hb
  | zero =>
    have ha' : a = 0 := hV.1.1 (a₂ := 0) (by simpa [TensorCat.partialTracePlus] using ha.symm)
    have hb' : b = 0 := hW.1.1 (a₂ := 0) (by simpa [TensorCat.partialTraceMinus] using hb.symm)
    simp [ha', hb']
  | add F F' _ _ hF hF' =>
    obtain ⟨a₁, ha₁⟩ := hV.1.2 (TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso F)
    obtain ⟨a₂, ha₂⟩ := hV.1.2 (TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso F')
    obtain ⟨b₁, hb₁⟩ := hW.1.2 (TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso F)
    obtain ⟨b₂, hb₂⟩ := hW.1.2 (TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso F')
    have hsum : a = a₁ + a₂ := hV.1.1 (by
      simp only [add_smul, ha₁, ha₂, ← ha]
      simp [TensorCat.partialTracePlus, MonoidalPreadditive.add_whiskerRight])
    have hsum' : b = b₁ + b₂ := hW.1.1 (by
      simp only [add_smul, hb₁, hb₂, ← hb]
      simp [TensorCat.partialTraceMinus, MonoidalPreadditive.whiskerLeft_add])
    rw [hsum, hsum', mul_add, mul_add, hF a₁ b₁ ha₁.symm hb₁.symm, hF' a₂ b₂ ha₂.symm hb₂.symm]

end RelativeModular
