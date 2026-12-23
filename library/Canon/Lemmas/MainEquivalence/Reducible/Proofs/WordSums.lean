import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PureWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordMaps
import Canon.Lemmas.MainEquivalence.Reducible.SumsOfParts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves

/-!
# Words in sums of labels

Words are additive in each label.  So two functors that agree on the words of pure labels agree on
all words.

## Main results

* `SatakeTheory.MainEquivalence.isSumFor_labelWords`: words in sums of labels.
* `SatakeTheory.MainEquivalence.AgreeOnWordsIn.agreeOnWords`: functors that agree on the words of pure
  labels.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor

open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒱 𝒲 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] [Category* 𝒲] {V : 𝒱 ⥤ sheafColours B} {E : 𝒲 ⥤ 𝒱} [Preadditive 𝒱]
  [Preadditive 𝒲] [V.Additive] [E.Additive]

section Sums

variable {n : ℕ} {S S₀ : Type*} [Fintype S] [Fintype S₀] {J : Fin n → Type*} [∀ i, Fintype (J i)]

omit [MonoidalCategory 𝒱] in
/-- Values in sums of labels. -/
theorem sum_wordValues_map {L L' : 𝒱 × (Fin n → 𝒲)} (u : S → (L.1 ⟶ L'.1))
    (w : ∀ i, J i → (L.2 i ⟶ L'.2 i)) :
    ∑ r : S × ∀ i, J i, (wordValues x V E n).map ((u r.1, fun i => w i (r.2 i)) : L ⟶ L') =
      (wordValues x V E n).map ((∑ s, u s, fun i => ∑ j, w i j) : L ⟶ L') := by
  have := monoidalPreadditive_colours (prod (localSystems X B) (pointTuples X n))
  have h := additive_colourPullback (prod.fst (localSystems X B) (pointTuples X n) ≫
    evaluationAt x B)
  have h' (i : Fin n) := additive_colourPullback (universalValue X B i)
  rw [Fintype.sum_prod_type]
  change ∑ s, ∑ r : ∀ i, J i, ((V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)).map (u s) ⊗ₘ
    tensorTupleMap fun i => (E ⋙ V ⋙ colourPullback (universalValue X B i)).map (w i (r i))) =
      (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)).map (∑ s, u s) ⊗ₘ
        tensorTupleMap fun i => (E ⋙ V ⋙ colourPullback (universalValue X B i)).map (∑ j, w i j)
  simp only [Functor.map_sum, ← tensor_sum, ← sum_tensor, sum_tensorTupleMap fun i j =>
    (E ⋙ V ⋙ colourPullback (universalValue X B i)).map (w i j)]

omit [MonoidalCategory 𝒱] in
/-- Values in sums of labels, with a first label. -/
theorem sum_wordValues_map_consHom {U U' : 𝒱} {W₀ W₀' : 𝒲} {W W' : Fin n → 𝒲} (u : S → (U ⟶ U'))
    (w₀ : S₀ → (W₀ ⟶ W₀')) (w : ∀ i, J i → (W i ⟶ W' i)) :
    ∑ r : S × S₀ × ∀ i, J i, (wordValues x V E (n + 1)).map
        (Prod.mkHom (u r.1) (consHom (w₀ r.2.1) fun i => w i (r.2.2 i))) =
      (wordValues x V E (n + 1)).map
        (Prod.mkHom (∑ s, u s) (consHom (∑ s, w₀ s) fun i => ∑ j, w i j)) := by
  have := monoidalPreadditive_colours (prod (localSystems X B) (pointTuples X (n + 1)))
  have h := additive_colourPullback (prod.fst (localSystems X B) (pointTuples X (n + 1)) ≫
    evaluationAt x B)
  have h' (i : Fin (n + 1)) := additive_colourPullback (universalValue X B i)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  change ∑ s, ∑ s₀, ∑ r : ∀ i, J i,
      ((V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)).map (u s) ⊗ₘ
        (E ⋙ V ⋙ colourPullback (universalValue X B 0)).map (w₀ s₀) ⊗ₘ tensorTupleMap fun i =>
          (E ⋙ V ⋙ colourPullback (universalValue X B i.succ)).map (w i (r i))) =
    (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)).map (∑ s, u s) ⊗ₘ
      (E ⋙ V ⋙ colourPullback (universalValue X B 0)).map (∑ s, w₀ s) ⊗ₘ tensorTupleMap fun i =>
        (E ⋙ V ⋙ colourPullback (universalValue X B i.succ)).map (∑ j, w i j)
  simp only [Functor.map_sum, ← tensor_sum, ← sum_tensor, sum_tensorTupleMap fun i j =>
    (E ⋙ V ⋙ colourPullback (universalValue X B i.succ)).map (w i j)]

end Sums

variable [IsProper X.hom] {𝒰 : Type*} [Category* 𝒰] [Preadditive 𝒰]

section Words

variable (F : sheafColours (localSystems X B) ⥤ 𝒰) [F.Additive] {n : ℕ}

omit [MonoidalCategory 𝒱] [Preadditive 𝒱] [Preadditive 𝒲] [V.Additive] [E.Additive] in
/-- Words are sums if their values are. -/
theorem isSumFor_of_sum_wordValues {L : 𝒱 × (Fin n → 𝒲)} {J : Type*} [Fintype J]
    {L' : J → 𝒱 × (Fin n → 𝒲)} {i : ∀ j, L' j ⟶ L} {p : ∀ j, L ⟶ L' j}
    (h : ∑ j, (wordValues x V E n).map (p j ≫ i j) = 𝟙 _) (P : sheafColours (pointTuples X n)) :
    IsSumFor (labelWords x V E n ⋙ F) (X := (L, P)) (Y := fun j => (L' j, P))
      (fun j => (i j, 𝟙 P)) (fun j => (p j, 𝟙 P)) := by
  have := monoidalPreadditive_colours (prod (localSystems X B) (pointTuples X n))
  have := additive_colourPullback (prod.fst (localSystems X B) (pointTuples X n))
  have := (integrateAdjunction X (localSystems X B) (ULift.{u} (Fin n))).left_adjoint_additive
  have h₂ : ∑ j, F.map ((integrate X _ _).map ((wordValues x V E n).map (p j ≫ i j) ⊗ₘ
      (colourPullback (prod.snd _ _)).map (𝟙 P ≫ 𝟙 P))) = 𝟙 _ := by
    rw [← F.map_sum, ← Functor.map_sum, ← sum_tensor, h, Category.comp_id,
      ← (wordValues x V E n).map_id]
    exact (labelWords x V E n ⋙ F).map_id (L, P)
  exact h₂

variable {U : 𝒱} {S S₀ : Type*} [Fintype S] [Fintype S₀] {U' : S → 𝒱} {i : ∀ s, U' s ⟶ U}
  {p : ∀ s, U ⟶ U' s} (h : ∑ s, p s ≫ i s = 𝟙 U) {W : Fin n → 𝒲} {J : Fin n → Type*}
  [∀ j, Fintype (J j)] {W' : ∀ j, J j → 𝒲} {i' : ∀ j l, W' j l ⟶ W j} {p' : ∀ j l, W j ⟶ W' j l}
  (h' : ∀ j, ∑ l, p' j l ≫ i' j l = 𝟙 (W j)) {W₀ : 𝒲} {W₀' : S₀ → 𝒲} {i₀ : ∀ s, W₀' s ⟶ W₀}
  {p₀ : ∀ s, W₀ ⟶ W₀' s} (h₀ : ∑ s, p₀ s ≫ i₀ s = 𝟙 W₀)

include h h'

omit [MonoidalCategory 𝒱] in
/-- **Words in sums of labels.** -/
theorem isSumFor_labelWords (P : sheafColours (pointTuples X n)) :
    IsSumFor (labelWords x V E n ⋙ F) (X := ((U, W), P)) (J := S × ∀ j, J j)
      (Y := fun r => ((U' r.1, fun j => W' j (r.2 j)), P))
      (fun r => ((i r.1, fun j => i' j (r.2 j)), 𝟙 P))
      (fun r => ((p r.1, fun j => p' j (r.2 j)), 𝟙 P)) := by
  have h₁ := sum_wordValues_map (x := x) (V := V) (E := E) (L := (U, W)) (L' := (U, W))
    (fun s => p s ≫ i s) fun j l => p' j l ≫ i' j l
  simp only [h, h'] at h₁
  have h₂ : ∑ r : S × ∀ j, J j, (wordValues x V E n).map
      ((show (U, W) ⟶ (U' r.1, fun j => W' j (r.2 j)) from (p r.1, fun j => p' j (r.2 j))) ≫
        (show (U' r.1, fun j => W' j (r.2 j)) ⟶ (U, W) from
          (i r.1, fun j => i' j (r.2 j)))) = 𝟙 _ :=
    h₁.trans ((wordValues x V E n).map_id (U, W))
  exact isSumFor_of_sum_wordValues F h₂ P

include h₀

omit [MonoidalCategory 𝒱] in
/-- Words in sums of labels, with a first label. -/
theorem isSumFor_labelWords_cons (P : sheafColours (pointTuples X (n + 1))) :
    IsSumFor (labelWords x V E (n + 1) ⋙ F) (X := ((U, Fin.cons W₀ W), P)) (J := S × S₀ × ∀ j, J j)
      (Y := fun r => ((U' r.1, Fin.cons (W₀' r.2.1) fun j => W' j (r.2.2 j)), P))
      (fun r => (Prod.mkHom (i r.1) (consHom (i₀ r.2.1) fun j => i' j (r.2.2 j)), 𝟙 P))
      (fun r => (Prod.mkHom (p r.1) (consHom (p₀ r.2.1) fun j => p' j (r.2.2 j)), 𝟙 P)) := by
  have h₁ := sum_wordValues_map_consHom (x := x) (V := V) (E := E) (fun s => p s ≫ i s)
    (fun s => p₀ s ≫ i₀ s) fun j l => p' j l ≫ i' j l
  simp only [h, h', h₀] at h₁
  refine isSumFor_of_sum_wordValues F (Eq.trans ?_ (h₁.trans ?_)) P
  · exact Finset.sum_congr rfl fun r _ => congrArg (fun a => (wordValues x V E (n + 1)).map
      (Prod.mkHom (p r.1 ≫ i r.1) a)) (consHom_comp ..)
  · exact (congrArg (fun a => (wordValues x V E (n + 1)).map (Prod.mkHom (𝟙 U) a))
      (consHom_id W₀ W)).trans ((wordValues x V E (n + 1)).map_id _)

end Words

/-- Each object is a **finite sum of objects of one weight**. -/
def HasWeightParts {C : Type*} [Category* C] [Preadditive C] (p : ℤ → ObjectProperty C) : Prop :=
  ∀ U : C, ∃ (S : Type) (_ : Fintype S) (U' : S → C) (i : ∀ s, U' s ⟶ U) (r : ∀ s, U ⟶ U' s),
    (∀ s, ∃ b, p b (U' s)) ∧ ∑ s, r s ≫ i s = 𝟙 U

variable [V.Monoidal] [MonoidalCategory 𝒲] [E.Monoidal]
  {F F' : sheafColours (localSystems X B) ⥤ 𝒰} [F.Additive] [F'.Additive]
  {p : ℤ → ObjectProperty 𝒱} {q : ℤ → ObjectProperty 𝒲}

/-- **Functors that agree on the words of pure labels** agree on all words, if they are zero at the
words of weight other than zero. -/
theorem AgreeOnWordsIn.agreeOnWords (h : AgreeOnWordsIn x V E (pureLabels p q) F F')
    (hp : HasWeightParts p) (hq : HasWeightParts q)
    (hpq : ∀ {b a U W}, p b U → q a W → p (b + a) (U ⊗ E.obj W))
    (hqq : ∀ {a a' W W'}, q a W → q a' W' → q (a + a') (W ⊗ W'))
    (h₀ : ∀ {n b} {a : Fin n → ℤ} {L : 𝒱 × (Fin n → 𝒲)} (P), p b L.1 → (∀ j, q (a j) (L.2 j)) →
      b + ∑ j, a j ≠ 0 → IsZero (F.obj ((labelWords x V E n).obj (L, P))) ∧
        IsZero (F'.obj ((labelWords x V E n).obj (L, P)))) :
    AgreeOnWords x V E F F' := by
  obtain ⟨Φ, h₁, h₂, h₃, h₄⟩ := h
  let Q (n : ℕ) : ObjectProperty ((𝒱 × (Fin n → 𝒲)) × sheafColours (pointTuples X n)) :=
    fun A => pureLabels p q n A.1
  have key (n : ℕ) : ∃ Ψ : labelWords x V E n ⋙ F ≅ labelWords x V E n ⋙ F',
      ∀ A : (Q n).FullSubcategory, Ψ.hom.app A.obj = (Φ A.property A.obj.2).hom := by
    let Ψ : (Q n).ι ⋙ labelWords x V E n ⋙ F ≅ (Q n).ι ⋙ labelWords x V E n ⋙ F' :=
      NatIso.ofComponents (fun A => Φ A.property A.obj.2) fun {A A'} f =>
        h₁ A.property A'.property f.hom
    refine exists_iso_of_parts Ψ fun ⟨⟨U, W⟩, P⟩ => ?_
    obtain ⟨S, _, U', i, r, hU', hr⟩ := hp U
    choose J _ W' i' r' hW' hr' using fun j => hq (W j)
    refine ⟨S × ∀ j, J j, inferInstance, _, _, _, isSumFor_labelWords F hr hr' P,
      isSumFor_labelWords F' hr hr' P, fun t => ?_⟩
    obtain ⟨b, hb⟩ := hU' t.1
    choose a ha using fun j => hW' j (t.2 j)
    exact or_iff_not_imp_left.2 fun h => h₀ P hb ha fun h' => h ⟨b, a, hb, ha, h'⟩
  choose Ψ hΨ using key
  refine ⟨Ψ, fun n i s hs U W P => ?_, fun n f hf₀ hf U W₀ W P => ?_, fun n f hf₀ hf U W₀ W P => ?_⟩
  · obtain ⟨S, _, U', u, r, hU', hr⟩ := hp U
    choose J _ W' w r' hW' hr' using fun j => hq (W j)
    refine (isSumFor_labelWords F hr hr' _).map_comp_eq_of_source
      (X' := ((U, W ∘ exchangeIndex i), P))
      (Y' := fun t => ((U' t.1, (fun j => W' j (t.2 j)) ∘ exchangeIndex i), P))
      (i' := fun t => ((u t.1, fun j => w _ (t.2 (exchangeIndex i j))), 𝟙 P))
      (t' := fun t => wordMap (exchangeValues x V E i hs (U' t.1) fun j => W' j (t.2 j)) P)
      (fun t => ?_) (Ψ (n + 1)).hom (Ψ (n + 1)).hom fun t => ?_
    · have h := wordMap_naturality (exchangeValues_naturality (V := V) (E := E) (x := x) i hs
        (u t.1) fun j => w j (t.2 j)) (𝟙 P)
      rw [CategoryTheory.Functor.map_id] at h
      exact h
    · obtain ⟨b, hb⟩ := hU' t.1
      choose a ha using fun j => hW' j (t.2 j)
      by_cases h : b + ∑ j, a j = 0
      · have h₅ : pureLabels p q (n + 1) (U' t.1, fun j => W' j (t.2 j)) := ⟨b, a, hb, ha, h⟩
        have h₆ : pureLabels p q (n + 1)
            (U' t.1, (fun j => W' j (t.2 j)) ∘ exchangeIndex i) :=
          ⟨b, a ∘ exchangeIndex i, hb, fun j => ha _, by
            rw [exchangeIndex_eq_swap]
            exact (congrArg (b + ·) (Equiv.sum_comp _ a)).trans h⟩
        rw [hΨ (n + 1) ⟨(_, _), h₅⟩, hΨ (n + 1) ⟨(_, _), h₆⟩]
        exact h₂ i hs h₅ h₆ P
      · exact (h₀ _ hb ha h).1.eq_of_src _ _
  · obtain ⟨S, _, U', u, r, hU', hr⟩ := hp U
    obtain ⟨S₀, _, W₀', w₀, r₀, hW₀', hr₀⟩ := hq W₀
    choose J _ W' w r' hW' hr' using fun j => hq (W j)
    refine (isSumFor_labelWords_cons F' hr hr' hr₀ P).map_comp_eq_of_target
      (X' := ((U ⊗ E.obj W₀, W), (colourPullback f).obj P))
      (Y' := fun t => ((U' t.1 ⊗ E.obj (W₀' t.2.1), fun j => W' j (t.2.2 j)), _))
      (p' := fun t => (Prod.mkHom (r t.1 ⊗ₘ E.map (r₀ t.2.1)) fun j => r' j (t.2.2 j), 𝟙 _))
      (t' := fun t => wordMap (moveValues V E hf₀ hf (U' t.1) (W₀' t.2.1)
        fun j => W' j (t.2.2 j)) P)
      (fun t => ?_) (Ψ n).hom (Ψ (n + 1)).hom fun t => ?_
    · have h := wordMap_naturality (moveValues_naturality (V := V) (E := E) (x := x) hf₀ hf
        (r t.1) (r₀ t.2.1) fun j => r' j (t.2.2 j)) (𝟙 P)
      rw [CategoryTheory.Functor.map_id] at h
      exact h
    · obtain ⟨b, hb⟩ := hU' t.1
      obtain ⟨a₀, ha₀⟩ := hW₀' t.2.1
      choose a ha using fun j => hW' j (t.2.2 j)
      have hs : b + ∑ j, (Fin.cons a₀ a : Fin (n + 1) → ℤ) j = b + a₀ + ∑ j, a j := by
        rw [Fin.sum_cons, add_assoc]
      have ha' (j) : q ((Fin.cons a₀ a : Fin (n + 1) → ℤ) j)
          ((Fin.cons (W₀' t.2.1) fun j => W' j (t.2.2 j) : Fin (n + 1) → 𝒲) j) :=
        Fin.cases ha₀ ha j
      by_cases h : b + a₀ + ∑ j, a j = 0
      · have h₅ : pureLabels p q n (U' t.1 ⊗ E.obj (W₀' t.2.1), fun j => W' j (t.2.2 j)) :=
          ⟨_, a, hpq hb ha₀, ha, h⟩
        have h₆ : pureLabels p q (n + 1)
            (U' t.1, Fin.cons (W₀' t.2.1) fun j => W' j (t.2.2 j)) := ⟨b, _, hb, ha', hs.trans h⟩
        rw [hΨ n ⟨(_, _), h₅⟩, hΨ (n + 1) ⟨(_, _), h₆⟩]
        exact h₃ hf₀ hf h₅ h₆ P
      · exact (h₀ _ hb ha' (hs.trans_ne h)).2.eq_of_tgt _ _
  · obtain ⟨S, _, U', u, r, hU', hr⟩ := hp U
    obtain ⟨S₀, _, W₀', w₀, r₀, hW₀', hr₀⟩ := hq W₀
    choose J _ W' w r' hW' hr' using fun j => hq (W j)
    refine (isSumFor_labelWords_cons F' hr hr' hr₀ P).map_comp_eq_of_target
      (X' := ((U, Fin.cons (W₀ ⊗ W 0) fun j => W j.succ), (colourPullback f).obj P))
      (Y' := fun t => ((U' t.1, Fin.cons (W₀' t.2.1 ⊗ W' 0 (t.2.2 0))
        fun j => W' j.succ (t.2.2 j.succ)), _))
      (p' := fun t => (Prod.mkHom (r t.1) (consHom (r₀ t.2.1 ⊗ₘ r' 0 (t.2.2 0))
        fun j => r' j.succ (t.2.2 j.succ)), 𝟙 _))
      (t' := fun t => wordMap (joinValues x V E hf₀ hf (U' t.1) (W₀' t.2.1)
        fun j => W' j (t.2.2 j)) P)
      (fun t => ?_) (Ψ (n + 1)).hom (Ψ (n + 2)).hom fun t => ?_
    · have h := wordMap_naturality (joinValues_naturality (V := V) (E := E) (x := x) hf₀ hf
        (r t.1) (r₀ t.2.1) fun j => r' j (t.2.2 j)) (𝟙 P)
      rw [CategoryTheory.Functor.map_id] at h
      exact h
    · obtain ⟨b, hb⟩ := hU' t.1
      obtain ⟨a₀, ha₀⟩ := hW₀' t.2.1
      choose a ha using fun j => hW' j (t.2.2 j)
      have hs : b + ∑ j, (Fin.cons a₀ a : Fin (n + 2) → ℤ) j =
          b + ∑ j, (Fin.cons (a₀ + a 0) fun j => a j.succ : Fin (n + 1) → ℤ) j := by
        rw [Fin.sum_cons, Fin.sum_cons, Fin.sum_univ_succ, add_assoc]
      have ha' (j) : q ((Fin.cons a₀ a : Fin (n + 2) → ℤ) j)
          ((Fin.cons (W₀' t.2.1) fun j => W' j (t.2.2 j) : Fin (n + 2) → 𝒲) j) :=
        Fin.cases ha₀ ha j
      by_cases h : b + ∑ j, (Fin.cons (a₀ + a 0) fun j => a j.succ : Fin (n + 1) → ℤ) j = 0
      · have h₅ : pureLabels p q (n + 1) (U' t.1, Fin.cons (W₀' t.2.1 ⊗ W' 0 (t.2.2 0))
            fun j => W' j.succ (t.2.2 j.succ)) :=
          ⟨b, _, hb, Fin.cases (hqq ha₀ (ha 0)) fun j => ha j.succ, h⟩
        have h₆ : pureLabels p q (n + 2)
            (U' t.1, Fin.cons (W₀' t.2.1) fun j => W' j (t.2.2 j)) := ⟨b, _, hb, ha', hs.trans h⟩
        rw [hΨ (n + 1) ⟨(_, _), h₅⟩, hΨ (n + 2) ⟨(_, _), h₆⟩]
        exact h₄ hf₀ hf h₅ h₆ P
      · exact (h₀ _ hb ha' (hs.trans_ne h)).2.eq_of_tgt _ _

end SatakeTheory.MainEquivalence

end
