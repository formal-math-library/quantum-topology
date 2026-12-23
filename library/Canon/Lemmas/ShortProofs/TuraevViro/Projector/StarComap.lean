/-
The states around a vertex along an increasing map of the vertices.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarLink

/-!
# The states around a vertex along an increasing map of the vertices

The completed labels and states around a vertex pull back along an increasing map of the
vertices to those around its preimage, with the same objects, vectors and covectors.

## Main results

* `ShortProofs.TuraevViroExtended.modelState_comap`: the states of a triangle.
* `ShortProofs.TuraevViroExtended.starObj_map`, `starColours_map`: objects and colours.
* `ShortProofs.TuraevViroExtended.starNode_map`, `starCovec_map`: vectors and covectors.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum TensorNetwork
open ShortProofs.TuraevViroRelative (StateIndex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {V V' : Type} [LinearOrder V] [LinearOrder V'] {f : V → V'} (hf : StrictMono f)
  (χ : V' → V' → SimpleClass C) (s : V' → V' → V' → StateIndex k C)

include hf in
omit [IsAlgClosed k] [IsFusion k C] in
/-- The object of an edge is that of its image. -/
theorem modelObj_comap (x y : V) :
    (modelEdges k fun a b => χ (f a) (f b)).obj x y = (modelEdges k χ).obj (f x) (f y) := by
  simp only [modelEdges, labelledEdges, edgeObject, hf.lt_iff_lt]

include hf in
omit [IsAlgClosed k] [IsFusion k C] in
/-- The duality of an edge is that of its image. -/
theorem modelDual_comap {x y : V} (h : x ≠ y) (h' : f x ≠ f y) :
    HEq ((modelEdges k fun a b => χ (f a) (f b)).dual x y h)
      ((modelEdges k χ).dual (f x) (f y) h') := by
  simp only [modelEdges, labelledEdges, hf.lt_iff_lt]
  split_ifs <;> exact (heq_ofEq _ _ _).trans (heq_ofEq _ _ _).symm

include hf in
/-- **The state of a triangle is that of its image.** -/
theorem modelState_comap {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxy' : f x ≠ f y) (hxz' : f x ≠ f z) (hyz' : f y ≠ f z) :
    HEq (modelState k (fun a b => χ (f a) (f b)) (fun a b c => s (f a) (f b) (f c)) x y z hxy
        hxz hyz)
      (modelState k χ s (f x) (f y) (f z) hxy' hxz' hyz') := by
  have ho := modelObj_comap k hf χ
  have key : ∀ a b c (hab : a < b) (hbc : b < c) (hab' : f a < f b) (hbc' : f b < f c),
      HEq (increasingState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
          (fun _ => traceDualOfIso k (Iso.refl _)) (fun a b => χ (f a) (f b)) (stateVec k)
          (stateCovec k) a b c hab hbc (s (f a) (f b) (f c)))
        (increasingState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
          (fun _ => traceDualOfIso k (Iso.refl _)) χ (stateVec k) (stateCovec k) (f a) (f b) (f c)
          hab' hbc' (s (f a) (f b) (f c))) := fun a b c hab hbc hab' hbc' =>
    (heq_pair (ho a c) (ho b c) (ho a b)).2
      ⟨(heq_conj_vector _ _ _ _).trans (heq_conj_vector _ _ _ _).symm,
        (heq_conj_covector _ _ _ _).trans (heq_conj_covector _ _ _ _).symm⟩
  have sw₁ : ∀ {a b c : V} (h : a ≠ b) (h' : f a ≠ f b)
      {t : (modelEdges k fun a b => χ (f a) (f b)).TriState b a c}
      {t' : (modelEdges k χ).TriState (f b) (f a) (f c)}, HEq t t' →
      HEq ((modelEdges k fun a b => χ (f a) (f b)).swapFirst h t)
        ((modelEdges k χ).swapFirst h' t') := fun {a b c} h h' _ _ ht =>
    heq_bendR_pair (ho a b) (ho b a) (ho b c) (ho a c) (modelDual_comap k hf χ h h') ht
  have sw₂ : ∀ {a b c : V} (h : b ≠ c) (h' : f b ≠ f c)
      {t : (modelEdges k fun a b => χ (f a) (f b)).TriState a c b}
      {t' : (modelEdges k χ).TriState (f a) (f c) (f b)}, HEq t t' →
      HEq ((modelEdges k fun a b => χ (f a) (f b)).swapLast h t)
        ((modelEdges k χ).swapLast h' t') := fun {a b c} h h' _ _ ht =>
    have hd := modelDual_comap k hf χ h h'
    have ht' := (heq_pair (ho a b) (ho c b) (ho a c)).1 ht
    (heq_pair (ho a c) (ho b c) (ho a b)).2
      ⟨heq_unbendL (ho b c) (ho c b) (ho a c) (ho a b) hd ht'.2,
        heq_bendL (ho b c) (ho c b) (ho a c) (ho a b) hd ht'.1⟩
  unfold modelState labelledState EdgeObjects.toOrder
  simp only [hf.lt_iff_lt]
  split_ifs
  all_goals beta_reduce
  · exact key _ _ _ _ _ _ _
  · exact sw₂ hyz hyz' (key _ _ _ _ _ _ _)
  · exact sw₂ hyz hyz' (sw₁ hxz hxz' (key _ _ _ _ _ _ _))
  · exact sw₁ hxy hxy' (key _ _ _ _ _ _ _)
  · exact sw₁ hxy hxy' (sw₂ hxz hxz' (key _ _ _ _ _ _ _))
  · exact sw₁ hxy hxy' (sw₂ hxz hxz' (sw₁ hyz hyz' (key _ _ _ _ _ _ _)))

variable (p : V) (χ₀ : V' → V' → SimpleClass C) (σ₀ : V' → V' → V' → StateIndex k C)
  (u v : V) (a b : SimpleClass C) (i : StateIndex k C)

include hf in
omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- The object of an edge at the vertex is that of its image. -/
theorem starObj_map (x : V) : starObj (f p) (f x) a = starObj p x a := by
  simp only [starObj, hf.lt_iff_lt]

include hf in
omit [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- The completed labels pull back. -/
theorem starLabels_map (g : V' → SimpleClass C) :
    (fun x y => starLabels (f p) χ₀ g (f x) (f y)) =
      starLabels p (fun x y => χ₀ (f x) (f y)) fun x => g (f x) := by
  funext x y
  simp only [starLabels, hf.injective.eq_iff]

include hf in
/-- The completed states pull back. -/
theorem starStates_map :
    (fun x y z => starStates k (f p) σ₀ (fun _ => i) (f x) (f y) (f z)) =
      starStates k p (fun x y z => σ₀ (f x) (f y) (f z)) fun _ => i := by
  funext x y z
  simp only [starStates, hf.injective.eq_iff]

include hf in
omit [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- The two colours pull back. -/
theorem starColours_map :
    (fun x => starColours (f v) a b (f x)) = starColours v a b := by
  funext x
  simp only [starColours, hf.injective.eq_iff]

include hf in
/-- **The vectors agree.** -/
theorem starNode_map :
    HEq (starNode k (f p) χ₀ σ₀ (f u) (f v) a b i)
      (starNode k p (fun x y => χ₀ (f x) (f y)) (fun x y z => σ₀ (f x) (f y) (f z))
        u v a b i) := by
  by_cases h : p ≠ u ∧ p ≠ v ∧ u ≠ v
  · have h' : f p ≠ f u ∧ f p ≠ f v ∧ f u ≠ f v :=
      ⟨hf.injective.ne h.1, hf.injective.ne h.2.1, hf.injective.ne h.2.2⟩
    have key := modelState_comap k hf (starLabels (f p) χ₀ (starColours (f v) a b))
      (starStates k (f p) σ₀ fun _ => i) h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
    have ho := modelObj_comap k hf (starLabels (f p) χ₀ (starColours (f v) a b))
    rw [starLabels_map hf p χ₀, starColours_map hf v a b] at key ho
    rw [starStates_map k hf p σ₀ i] at key
    rw [starNode, dif_pos h', starNode, dif_pos h]
    refine (heq_conj_vector _ _ _ _).trans (HEq.trans ?_ (heq_conj_vector _ _ _ _).symm)
    exact ((heq_pair (ho p v) (ho u v) (ho p u)).1 key).1.symm
  · rw [starNode, dif_neg (by simpa [hf.injective.eq_iff] using h), starNode, dif_neg h,
      starObj_map hf p a u, starObj_map hf p b v, modelObj_comap k hf χ₀ u v]

include hf in
/-- **The covectors agree.** -/
theorem starCovec_map :
    HEq (starCovec k (f p) χ₀ σ₀ (f u) (f v) a b i)
      (starCovec k p (fun x y => χ₀ (f x) (f y)) (fun x y z => σ₀ (f x) (f y) (f z))
        u v a b i) := by
  by_cases h : p ≠ u ∧ p ≠ v ∧ u ≠ v
  · have h' : f p ≠ f u ∧ f p ≠ f v ∧ f u ≠ f v :=
      ⟨hf.injective.ne h.1, hf.injective.ne h.2.1, hf.injective.ne h.2.2⟩
    have key := modelState_comap k hf (starLabels (f p) χ₀ (starColours (f v) a b))
      (starStates k (f p) σ₀ fun _ => i) h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
    have ho := modelObj_comap k hf (starLabels (f p) χ₀ (starColours (f v) a b))
    rw [starLabels_map hf p χ₀, starColours_map hf v a b] at key ho
    rw [starStates_map k hf p σ₀ i] at key
    rw [starCovec, dif_pos h', starCovec, dif_pos h]
    refine (heq_conj_covector _ _ _ _).trans (HEq.trans ?_ (heq_conj_covector _ _ _ _).symm)
    exact ((heq_pair (ho p v) (ho u v) (ho p u)).1 key).2.symm
  · rw [starCovec, dif_neg (by simpa [hf.injective.eq_iff] using h), starCovec, dif_neg h,
      starObj_map hf p a u, starObj_map hf p b v, modelObj_comap k hf χ₀ u v]

end ShortProofs.TuraevViroExtended
