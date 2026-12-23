import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Blocks

/-!
# The pure block of a word in a sum of two mixed actions

Along any sequence of signed colours the functor of one of two mixed actions is a summand of that
of their sum. A dot and a crossing of upward strands respect this summand. So do their mates, the
dot and the crossing of downward strands: a strand that a unit sends to the other action meets a
counit that kills it.

## Main definitions

* `Canon.TwoKacMoody.Action.mateDot`, `Canon.TwoKacMoody.Action.mateCross`: the two mates.
* `Canon.TwoKacMoody.Action.Blocks.inclPath`: the summand.

## Main statements

* `Canon.TwoKacMoody.Action.Blocks.inclPath_mateDot`,
  `Canon.TwoKacMoody.Action.Blocks.inclPath_mateCross`: mates respect the summand.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u}

section mate

variable (A : Action k D I)

/-- The mate of a dot: a dot on a downward strand. -/
def mateDot (i : I) (M : D) : (A.G (neg i)).obj M ⟶ (A.G (neg i)).obj M :=
  A.unitApp i ((A.G (neg i)).obj M) ≫
    (A.G (neg i)).map ((A.dot i).app ((A.G (neg i)).obj M) ≫ A.counitApp i M)

/-- The part of the mate of a crossing below the outer unit. -/
def mateCrossInner (i j : I) (M : D) :
    (A.G (pos j)).obj ((A.G (neg i)).obj ((A.G (neg j)).obj M)) ⟶ (A.G (neg i)).obj M :=
  A.unitApp i _ ≫ (A.G (neg i)).map (A.crossApp i j _ ≫
    (A.G (pos j)).map (A.counitApp i ((A.G (neg j)).obj M)) ≫ A.counitApp j M)

/-- The mate of a crossing: a crossing of downward strands. -/
def mateCross (i j : I) (M : D) :
    (A.G (neg i)).obj ((A.G (neg j)).obj M) ⟶ (A.G (neg j)).obj ((A.G (neg i)).obj M) :=
  A.unitApp j _ ≫ (A.G (neg j)).map (A.mateCrossInner i j M)

@[reassoc]
lemma mateDot_naturality (i : I) {M N : D} (f : M ⟶ N) :
    (A.G (neg i)).map f ≫ A.mateDot i N = A.mateDot i M ≫ (A.G (neg i)).map f := by
  rw [mateDot, mateDot, Category.assoc, unitApp_naturality_assoc, ← Functor.map_comp,
    ← Functor.map_comp, Category.assoc, NatTrans.naturality_assoc, counitApp_naturality]

@[reassoc]
lemma mateCrossInner_naturality (i j : I) {M N : D} (f : M ⟶ N) :
    (A.G (pos j)).map ((A.G (neg i)).map ((A.G (neg j)).map f)) ≫ A.mateCrossInner i j N =
      A.mateCrossInner i j M ≫ (A.G (neg i)).map f := by
  rw [mateCrossInner, mateCrossInner, Category.assoc, unitApp_naturality_assoc,
    ← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc,
    crossApp_naturality_assoc, ← Functor.map_comp_assoc, counitApp_naturality,
    Functor.map_comp_assoc, counitApp_naturality]

@[reassoc]
lemma mateCross_naturality (i j : I) {M N : D} (f : M ⟶ N) :
    (A.G (neg i)).map ((A.G (neg j)).map f) ≫ A.mateCross i j N =
      A.mateCross i j M ≫ (A.G (neg j)).map ((A.G (neg i)).map f) := by
  rw [mateCross, mateCross, Category.assoc, unitApp_naturality_assoc, ← Functor.map_comp,
    ← Functor.map_comp, mateCrossInner_naturality]

end mate

namespace MixedCrossings

variable {A B : Action k D I} (X : MixedCrossings A B) (i j : I) {M N : D} (f : M ⟶ N)

@[reassoc]
lemma r_naturality : (A.G (pos i)).map ((B.G (pos i)).map f) ≫ X.r i N =
    X.r i M ≫ (A.G (pos i)).map ((B.G (pos i)).map f) :=
  (X.stay₁₂ i).naturality f

@[reassoc]
lemma r'_naturality : (B.G (pos i)).map ((A.G (pos i)).map f) ≫ X.r' i N =
    X.r' i M ≫ (B.G (pos i)).map ((A.G (pos i)).map f) :=
  (X.stay₂₁ i).naturality f

@[reassoc]
lemma f_naturality : (A.G (pos i)).map ((B.G (pos j)).map f) ≫ X.f i j N =
    X.f i j M ≫ (B.G (pos j)).map ((A.G (pos i)).map f) :=
  (X.swap₁₂ i j).naturality f

@[reassoc]
lemma g_naturality : (B.G (pos i)).map ((A.G (pos j)).map f) ≫ X.g i j N =
    X.g i j M ≫ (A.G (pos j)).map ((B.G (pos i)).map f) :=
  (X.swap₂₁ i j).naturality f

end MixedCrossings

namespace Blocks

variable {A B S : Action k D I} {X : MixedCrossings A B} (T : Blocks X S)

/-- The summand of a word of functors of the first action. -/
def inclPath : ∀ (w : SignedSequence I) (M : D), A.pathObj w M ⟶ S.pathObj w M
  | [], M => 𝟙 M
  | s :: w, M => (A.G s).map (inclPath w M) ≫ (T.incl₁ s).app _

/-- The projection to the summand. -/
def projPath : ∀ (w : SignedSequence I) (M : D), S.pathObj w M ⟶ A.pathObj w M
  | [], M => 𝟙 M
  | s :: w, M => (T.proj₁ s).app _ ≫ (A.G s).map (projPath w M)

@[simp] lemma inclPath_nil (M : D) : T.inclPath [] M = 𝟙 M := rfl

lemma inclPath_cons (s : SignedIndex I) (w : SignedSequence I) (M : D) :
    T.inclPath (s :: w) M = (A.G s).map (T.inclPath w M) ≫ (T.incl₁ s).app (S.pathObj w M) :=
  rfl

@[reassoc (attr := simp)]
lemma inclPath_projPath (w : SignedSequence I) (M : D) :
    T.inclPath w M ≫ T.projPath w M = 𝟙 _ := by
  induction w with
  | nil => exact Category.comp_id _
  | cons s w ih =>
    have h : (T.incl₁ s).app (S.pathObj w M) ≫ (T.proj₁ s).app _ = 𝟙 _ :=
      congrArg (fun f => f.app (S.pathObj w M)) (T.incl_proj₁₁ s)
    show ((A.G s).map (T.inclPath w M) ≫ _) ≫ _ ≫ _ = _
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((reassoc_of% h) ((A.G s).map (T.projPath w M)))).trans ?_)
    rw [← Functor.map_comp, ih]
    exact (A.G s).map_id _

@[reassoc]
lemma inclPath_naturality (w : SignedSequence I) {M N : D} (f : M ⟶ N) :
    A.pathMap w f ≫ T.inclPath w N = T.inclPath w M ≫ S.pathMap w f := by
  induction w with
  | nil => exact (Category.comp_id f).trans (Category.id_comp f).symm
  | cons s w ih =>
    show (A.G s).map _ ≫ _ ≫ _ = (_ ≫ _) ≫ (S.G s).map _
    rw [← Functor.map_comp_assoc, ih, Functor.map_comp_assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((T.incl₁ s).naturality _)

lemma inclPath_append (u v : SignedSequence I) (M : D) :
    T.inclPath (u ++ v) M = eqToHom (A.pathObj_append u v M) ≫ A.pathMap u (T.inclPath v M) ≫
      T.inclPath u (S.pathObj v M) ≫ eqToHom (S.pathObj_append u v M).symm := by
  induction u with
  | nil => simp; erw [Category.id_comp]
  | cons s u ih =>
    show (A.G s).map (T.inclPath (u ++ v) M) ≫ _ = _
    simp only [ih, inclPath_cons, pathMap_cons, pathObj_cons, Functor.map_comp, Category.assoc,
      eqToHom_map]
    congr 3
    exact (eqToHom_naturality (fun N => (T.incl₁ s).app N) (S.pathObj_append u v M).symm).symm

/-- A map at a place of the word respects the summand if it does at that place. -/
lemma inclPath_slice (l m m' r : SignedSequence I) (M : D)
    {g : A.pathObj m (A.pathObj r M) ⟶ A.pathObj m' (A.pathObj r M)}
    {g' : A.pathObj m (S.pathObj r M) ⟶ A.pathObj m' (S.pathObj r M)}
    {f : S.pathObj m (S.pathObj r M) ⟶ S.pathObj m' (S.pathObj r M)}
    (hg : A.pathMap m (T.inclPath r M) ≫ g' = g ≫ A.pathMap m' (T.inclPath r M))
    (h : T.inclPath m (S.pathObj r M) ≫ f = g' ≫ T.inclPath m' (S.pathObj r M))
    (h₁ : S.pathObj (l ++ m ++ r) M = S.pathObj l (S.pathObj m (S.pathObj r M)))
    (h₂ : S.pathObj l (S.pathObj m' (S.pathObj r M)) = S.pathObj (l ++ m' ++ r) M)
    (h₁' : A.pathObj (l ++ m ++ r) M = A.pathObj l (A.pathObj m (A.pathObj r M)))
    (h₂' : A.pathObj l (A.pathObj m' (A.pathObj r M)) = A.pathObj (l ++ m' ++ r) M) :
    T.inclPath (l ++ m ++ r) M ≫ eqToHom h₁ ≫ S.pathMap l f ≫ eqToHom h₂ =
      (eqToHom h₁' ≫ A.pathMap l g ≫ eqToHom h₂') ≫ T.inclPath (l ++ m' ++ r) M := by
  rw [inclPath_append T (l ++ m) r, inclPath_append T (l ++ m') r, inclPath_append T l m,
    inclPath_append T l m', pathMap_append A l m, pathMap_append A l m']
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← inclPath_naturality_assoc]
  congr 1
  simp only [← Category.assoc (A.pathMap l _) (A.pathMap l _), ← pathMap_comp, h,
    reassoc_of% hg]

/-- A dot respects the summand. -/
lemma inclPath_dot (i : I) (M : D) :
    T.inclPath [pos i] M ≫ (S.dot i).app M = (A.dot i).app M ≫ T.inclPath [pos i] M := by
  simp only [inclPath_cons, inclPath_nil]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact T.dot₁ i M

/-- A crossing respects the summand. -/
lemma inclPath_cross (i j : I) (M : D) :
    T.inclPath [pos i, pos j] M ≫ S.crossApp i j M =
      A.crossApp i j M ≫ T.inclPath [pos j, pos i] M := by
  simp only [inclPath_cons, inclPath_nil]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id,
    Category.id_comp]
  exact T.cross₁₁ i j M

include T in
/-- One step of a mate: only the summand of the first action survives the unit. -/
lemma incl_mate (i : I) {L₁ L R₁ R : D} (ℓ : L₁ ⟶ L) (r : R₁ ⟶ R)
    {h : (S.G (pos i)).obj L ⟶ R} {h₁ : (A.G (pos i)).obj L₁ ⟶ R₁}
    (hA : (A.G (pos i)).map ℓ ≫ (T.incl₁ (pos i)).app L ≫ h = h₁ ≫ r)
    (hB : (B.G (pos i)).map ℓ ≫ (T.incl₂ (pos i)).app L ≫ h = 0) :
    ℓ ≫ S.unitApp i L ≫ (S.G (neg i)).map h =
      (A.unitApp i L₁ ≫ (A.G (neg i)).map h₁) ≫
        (A.G (neg i)).map r ≫ (T.incl₁ (neg i)).app R := by
  rw [T.unit_eq, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc,
    A.unitApp_naturality_assoc, B.unitApp_naturality_assoc, blockIn₂_inner, blockIn₂_inner,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hA, hB, Functor.map_comp_assoc,
    Functor.map_zero, Limits.zero_comp, Limits.comp_zero, add_zero, Category.assoc]

/-- The mate of a dot respects the summand. -/
lemma inclPath_mateDot (i : I) (M : D) :
    T.inclPath [neg i] M ≫ S.mateDot i M = A.mateDot i M ≫ T.inclPath [neg i] M := by
  simp only [inclPath_cons, inclPath_nil]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  refine (T.incl_mate i ((T.incl₁ (neg i)).app M) (𝟙 M)
    (h₁ := (A.dot i).app _ ≫ A.counitApp i M) ?_ ?_).trans ?_
  · rw [Category.comp_id, ← T.counit₁₁, blockIn₂, Category.assoc,
      reassoc_of% T.dot₁ i ((S.G (neg i)).obj M), NatTrans.naturality_assoc]
  · rw [reassoc_of% T.dot₂ i ((S.G (neg i)).obj M), NatTrans.naturality_assoc,
      ← Category.assoc _ _ (S.counitApp i M), ← blockIn₂, T.counit₂₁, Limits.comp_zero]
  · rw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl

include T in
/-- One step of a mate that vanishes on both summands vanishes. -/
lemma incl_mate_eq_zero (i : I) {L₁ L R : D} (ℓ : L₁ ⟶ L) {h : (S.G (pos i)).obj L ⟶ R}
    (hA : (A.G (pos i)).map ℓ ≫ (T.incl₁ (pos i)).app L ≫ h = 0)
    (hB : (B.G (pos i)).map ℓ ≫ (T.incl₂ (pos i)).app L ≫ h = 0) :
    ℓ ≫ S.unitApp i L ≫ (S.G (neg i)).map h = 0 := by
  rw [T.incl_mate i ℓ (𝟙 R) (h₁ := 0) (by rw [hA, Limits.zero_comp]) hB]
  simp

section crossing

variable (i j : I) (M : D)

/-- The inclusion of two downward strands of the first action. -/
abbrev inclDown : (A.G (neg i)).obj ((A.G (neg j)).obj M) ⟶
    (S.G (neg i)).obj ((S.G (neg j)).obj M) :=
  blockIn₂ (T.incl₁ (neg i)) (T.incl₁ (neg j)) M

/-- The two counits after a crossing, on strands of the first action. -/
lemma caps₁₁ : (A.G (pos j)).map ((A.G (pos i)).map (T.inclDown i j M)) ≫
    blockIn₂ (T.incl₁ (pos j)) (T.incl₁ (pos i)) _ ≫
      (S.G (pos j)).map (S.counitApp i _) ≫ S.counitApp j M =
      (A.G (pos j)).map (A.counitApp i ((A.G (neg j)).obj M)) ≫ A.counitApp j M := by
  rw [← T.counit₁₁ j M, ← Category.assoc (blockIn₂ _ _ _) ((S.G (pos j)).map _), blockIn₂_inner,
    Category.assoc, ← Functor.map_comp_assoc]
  have h : (A.G (pos i)).map (T.inclDown i j M) ≫ (T.incl₁ (pos i)).app _ ≫ S.counitApp i _ =
      A.counitApp i ((A.G (neg j)).obj M) ≫ (T.incl₁ (neg j)).app M := by
    rw [inclDown, blockIn₂, Functor.map_comp_assoc, ← Category.assoc _ _ (S.counitApp i _),
      ← blockIn₂, T.counit₁₁, counitApp_naturality]
  rw [h, Functor.map_comp_assoc, ← Category.assoc _ _ (S.counitApp j M), ← blockIn₂]

/-- A strand of the second action under the inner counit is killed. -/
lemma caps_inner₂ {F : D ⥤ D} [F.Additive] (a : F ⟶ S.G (pos j)) :
    F.map ((B.G (pos i)).map (T.inclDown i j M)) ≫ blockIn₂ a (T.incl₂ (pos i)) _ ≫
      (S.G (pos j)).map (S.counitApp i _) ≫ S.counitApp j M = 0 := by
  rw [← Category.assoc (blockIn₂ _ _ _), blockIn₂_inner, Category.assoc, ← Functor.map_comp_assoc]
  have h : (B.G (pos i)).map (T.inclDown i j M) ≫ (T.incl₂ (pos i)).app _ ≫ S.counitApp i _ =
      0 := by
    rw [inclDown, blockIn₂, Functor.map_comp_assoc, ← Category.assoc _ _ (S.counitApp i _),
      ← blockIn₂, T.counit₂₁, Limits.comp_zero]
  rw [h, Functor.map_zero, Limits.zero_comp]

/-- A strand of the second action under the outer counit is killed. -/
lemma caps₂₁ : (B.G (pos j)).map ((A.G (pos i)).map (T.inclDown i j M)) ≫
    blockIn₂ (T.incl₂ (pos j)) (T.incl₁ (pos i)) _ ≫
      (S.G (pos j)).map (S.counitApp i _) ≫ S.counitApp j M = 0 := by
  rw [← Category.assoc (blockIn₂ _ _ _), blockIn₂_inner, Category.assoc, ← Functor.map_comp_assoc]
  have h : (A.G (pos i)).map (T.inclDown i j M) ≫ (T.incl₁ (pos i)).app _ ≫ S.counitApp i _ =
      A.counitApp i ((A.G (neg j)).obj M) ≫ (T.incl₁ (neg j)).app M := by
    rw [inclDown, blockIn₂, Functor.map_comp_assoc, ← Category.assoc _ _ (S.counitApp i _),
      ← blockIn₂, T.counit₁₁, counitApp_naturality]
  rw [h, Functor.map_comp_assoc, ← Category.assoc _ _ (S.counitApp j M), ← blockIn₂, T.counit₂₁,
    Limits.comp_zero]

/-- The inner step on the summand of the first action. -/
lemma inclDown_mateCrossInner :
    ((A.G (pos j)).map (T.inclDown i j M) ≫ (T.incl₁ (pos j)).app _) ≫ S.mateCrossInner i j M =
      A.mateCrossInner i j M ≫ (T.incl₁ (neg i)).app M := by
  rw [mateCrossInner, T.incl_mate i _ (𝟙 M) (h₁ := A.crossApp i j _ ≫
      (A.G (pos j)).map (A.counitApp i ((A.G (neg j)).obj M)) ≫ A.counitApp j M),
    CategoryTheory.Functor.map_id, Category.id_comp]
  · rfl
  · rw [Category.comp_id, Functor.map_comp_assoc, ← Category.assoc _ _ (S.crossApp i j _ ≫ _),
      ← blockIn₂, reassoc_of% T.cross₁₁, crossApp_naturality_assoc, T.caps₁₁]
  · rw [Functor.map_comp_assoc, ← Category.assoc _ _ (S.crossApp i j _ ≫ _), ← blockIn₂]
    rcases eq_or_ne i j with rfl | hij
    · rw [reassoc_of% T.cross₂₁_self, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        Category.assoc, X.r'_naturality_assoc, X.g_naturality_assoc]
      rw [T.caps₂₁ i i M, T.caps_inner₂ i i M (T.incl₁ (pos i))]
      simp
    · rw [reassoc_of% T.cross₂₁_of_ne i j hij, X.g_naturality_assoc]
      rw [T.caps_inner₂ i j M (T.incl₁ (pos j))]
      simp

/-- The inner step below a strand of the second action vanishes. -/
lemma inclDown_mateCrossInner₂ :
    ((B.G (pos j)).map (T.inclDown i j M) ≫ (T.incl₂ (pos j)).app _) ≫ S.mateCrossInner i j M =
      0 := by
  rw [mateCrossInner]
  refine T.incl_mate_eq_zero i _ ?_ ?_
  · rw [Functor.map_comp_assoc, ← Category.assoc _ _ (S.crossApp i j _ ≫ _), ← blockIn₂]
    rcases eq_or_ne i j with rfl | hij
    · rw [reassoc_of% T.cross₁₂_self, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        Category.assoc, X.r_naturality_assoc, X.f_naturality_assoc]
      rw [T.caps₂₁ i i M, T.caps_inner₂ i i M (T.incl₁ (pos i))]
      simp
    · rw [reassoc_of% T.cross₁₂_of_ne i j hij, X.f_naturality_assoc]
      rw [T.caps₂₁ i j M]
      simp
  · rw [Functor.map_comp_assoc, ← Category.assoc _ _ (S.crossApp i j _ ≫ _), ← blockIn₂,
      reassoc_of% T.cross₂₂, crossApp_naturality_assoc,
      T.caps_inner₂ i j M (T.incl₂ (pos j)), Limits.comp_zero]

/-- The mate of a crossing respects the summand. -/
lemma inclPath_mateCross :
    T.inclPath [neg i, neg j] M ≫ S.mateCross i j M =
      A.mateCross i j M ≫ T.inclPath [neg j, neg i] M := by
  simp only [inclPath_cons, inclPath_nil]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id,
    Category.id_comp]
  show T.inclDown i j M ≫ _ = A.mateCross i j M ≫ T.inclDown j i M
  rw [mateCross, T.incl_mate j (T.inclDown i j M) ((T.incl₁ (neg i)).app M)
    (h₁ := A.mateCrossInner i j M)]
  · rfl
  · rw [← Category.assoc]
    exact T.inclDown_mateCrossInner i j M
  · rw [← Category.assoc]
    exact T.inclDown_mateCrossInner₂ i j M

end crossing

end Blocks

end Canon.TwoKacMoody.Action

end
