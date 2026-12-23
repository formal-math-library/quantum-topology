import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.SuperMonoidal
import Canon.HigherFusion.FusionTwo.Classification.Centre

/-!
# The central functor of super vector spaces to the two-vertex model

The half-braiding past an object carries the line of a basis vector at the first bits of a state
to its line at the last bits.

## Main definitions

* `ShortProofs.HigherFusion.TwoVertex.centralCat`: the model with its central functor.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat groupCohomology

namespace ShortProofs.HigherFusion.TwoVertex

variable {k : Type u} [Field k] {i j l : Fin 2}

section Single

variable {x y z : Obj k i j}

/-- A composite at a line that the first 2-morphism sends to one line. -/
theorem toFun_comp_single {V W U : Arrow x y} {f : V ⟶ W} (g : W ⟶ U) {s : State}
    {p m₀ : List ℕ} {c : k} (q : List ℕ) (hm : m₀ ∈ basis W.word s)
    (h : ∀ m ∈ basis W.word s, Mat.toFun f s p m = if m₀ = m then c else 0) :
    Mat.toFun (f ≫ g) s p q = c * Mat.toFun g s m₀ q := by
  rw [toFun_comp, Finset.sum_eq_single m₀]
  · rw [h m₀ hm, if_pos rfl]
  · intro m hm' hne
    rw [h m hm', if_neg fun e => hne e.symm, zero_mul]
  · exact fun h' => absurd hm h'

/-- A whiskering on the right at a line that the 2-morphism sends to one line. -/
theorem toFun_whiskerRight_single {V V' : Arrow x y} (f : V ⟶ V') (W : Arrow y z) {s : State}
    {a₁ a₂ b₀ : List ℕ} {c : k} (ha : a₁.length = V.word.length)
    (ha₂ : a₂ ∈ basis W.word (endState V.word s a₁))
    (h : ∀ b ∈ basis V'.word s, Mat.toFun f s a₁ b = if b₀ = b then c else 0)
    (hb₀ : b₀.length = V'.word.length) (m : List ℕ)
    (hm : m ∈ basis (V'.word ++ W.word) s) :
    Mat.toFun (whiskerRightMat f W) s (a₁ ++ a₂) m = if b₀ ++ a₂ = m then c else 0 := by
  obtain ⟨b₁, b₂, rfl, hl, h₁, -⟩ := exists_split hm
  rw [toFun_whiskerRight f W b₂ ha ha₂ hl, h b₁ h₁, ← ite_and]
  refine if_congr ⟨?_, fun e => ?_⟩ rfl rfl
  · rintro ⟨rfl, rfl⟩; rfl
  · obtain ⟨e₁, e₂⟩ := List.append_inj e (hb₀.trans hl.symm)
    exact ⟨e₂, e₁⟩

/-- A whiskering on the left at a line that the 2-morphism sends to one line. -/
theorem toFun_whiskerLeft_single (V : Arrow x y) {W W' : Arrow y z} (f : W ⟶ W') {s : State}
    {a₁ a₂ b₀ : List ℕ} {c : k} (hs : s ∈ states x.bits) (ha : a₁ ∈ basis V.word s)
    (h : ∀ b ∈ basis W'.word (endState V.word s a₁),
      Mat.toFun f (endState V.word s a₁) a₂ b = if b₀ = b then c else 0) (m : List ℕ)
    (hm : m ∈ basis (V.word ++ W'.word) s) :
    Mat.toFun (whiskerLeftMat V f) s (a₁ ++ a₂) m = if a₁ ++ b₀ = m then c else 0 := by
  obtain ⟨b₁, b₂, rfl, hl, -, h₂⟩ := exists_split hm
  rw [toFun_whiskerLeft V f a₂ b₂ hs ha hl]
  by_cases he : a₁ = b₁
  · subst he
    rw [if_pos rfl, h b₂ h₂]
    simp only [List.append_right_inj]
  · rw [if_neg he, if_neg fun e => he (List.append_inj_left e ((length_of_mem ha).trans hl.symm))]

/-- Matrices of equalities between two 2-morphisms change nothing. -/
theorem toFun_chain₂ {V₀ V₁ W₁ V₂ W₂ W₃ : Arrow x y} (e₁ : V₀ = V₁) (f : V₁ ⟶ W₁)
    (e₂ : W₁ = V₂) (g : V₂ ⟶ W₂) (e₃ : W₂ = W₃) (s : State) (a c : List ℕ) :
    Mat.toFun (eqToHom e₁ ≫ f ≫ eqToHom e₂ ≫ g ≫ eqToHom e₃) s a c =
      ∑ b ∈ basis W₁.word s, Mat.toFun f s a b * Mat.toFun g s b c := by
  subst e₁; subst e₂; subst e₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact toFun_comp f g s a c

end Single

omit [Field k] in
theorem take_mem_states (x : Obj k i j) {s : State} (hs : s ∈ states x.bits) :
    s.take i.val ∈ states i.val :=
  mem_states.2 (by rw [List.length_take, mem_states.1 hs, Nat.min_eq_left x.left_le])

omit [Field k] in
theorem drop_mem_states (x : Obj k i j) {s : State} (hs : s ∈ states x.bits) :
    s.drop (x.bits - j.val) ∈ states j.val :=
  mem_states.2 (by
    have := x.right_le
    rw [List.length_drop, mem_states.1 hs]; omega)

omit [Field k] in
theorem length_eq_left (x : Obj k i j) {s : State} (hs : s ∈ states x.bits) :
    s.length = i.val + (x.bits - i.val) := by
  have := x.left_le
  rw [mem_states.1 hs]; omega

omit [Field k] in
theorem le_length (x : Obj k i j) {s : State} (hs : s ∈ states x.bits) :
    x.bits - j.val ≤ s.length := by
  rw [mem_states.1 hs]; omega

theorem line_shift {X : SV k} {s : State} (hs : s ∈ states i.val) (c : ZMod 2) (a : X.ι) :
    line i X (shift c s) a = flipBy c (superArrow i X).word (line i X s a) := by
  rcases eq_zero_or_one c with rfl | rfl
  · rw [shift_zero]; rfl
  · exact (line_data hs a).2.2.2.2

variable (e : SV k)

/-- The action on the source side. -/
noncomputable def rightAct (x : (gray k).hom i j) : Arrow (k := k) x x :=
  ((gray k).actRight x).obj ((superFun k i).obj e)

/-- The action on the target side. -/
noncomputable def leftAct (x : (gray k).hom i j) : Arrow (k := k) x x :=
  ((gray k).actLeft x).obj ((superFun k j).obj e)

theorem word_rightAct (x : Obj k i j) :
    (rightAct e x).word = (superArrow i e).word.map (padRight (x.bits - i.val)) :=
  word_actRight _ _

theorem word_leftAct (x : Obj k i j) :
    (leftAct e x).word = (superArrow j e).word.map (padLeft (x.bits - j.val)) :=
  word_actLeft _ _

variable {e} {x : Obj k i j} {s : State}

theorem basis_rightAct (hs : s ∈ states x.bits) :
    basis (rightAct e x).word s = basis (superArrow i e).word (s.take i.val) := by
  rw [word_rightAct]
  exact basis_padRight _ (superArrow i e).typed (length_eq_left x hs)

theorem basis_leftAct (hs : s ∈ states x.bits) :
    basis (leftAct e x).word s = basis (superArrow j e).word (s.drop (x.bits - j.val)) := by
  rw [word_leftAct]
  exact basis_padLeft _ (le_length x hs)

theorem right_data (hs : s ∈ states x.bits) (a : e.ι) :
    endState (rightAct e x).word s (line i e (s.take i.val) a) = s ∧
      flux (rightAct e x).word (line i e (s.take i.val) a) = 0 ∧
      parity (rightAct e x).word (line i e (s.take i.val) a) = par e a ∧
      sign (rightAct e x).word (line i e (s.take i.val) a) = 0 ∧
      line i e ((shift 1 s).take i.val) a =
        flip (rightAct e x).word (line i e (s.take i.val) a) := by
  have hs' := take_mem_states x hs
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := line_data (X := e) hs' a
  simp only [flux, parity, sign] at h₂ h₃ h₄ ⊢
  have ht : IsTyped i.val (superArrow i e).word i.val := (superArrow i e).typed
  rw [word_rightAct, endState_padRight _ ht (length_eq_left x hs)
    (line_mem hs' a), h₁, total_map_padRight, total_map_padRight, total_map_padRight,
    flip_map_padRight, h₂, h₃, h₄, ← shift_take, h₅]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  rw [show flux (superArrow i e).word (line i e (s.take i.val) a) = 0 from h₂, shift_zero,
    List.take_append_drop]

theorem left_data (hs : s ∈ states x.bits) (a : e.ι) :
    endState (leftAct e x).word s (line j e (s.drop (x.bits - j.val)) a) = s ∧
      flux (leftAct e x).word (line j e (s.drop (x.bits - j.val)) a) = 0 ∧
      parity (leftAct e x).word (line j e (s.drop (x.bits - j.val)) a) = par e a ∧
      sign (leftAct e x).word (line j e (s.drop (x.bits - j.val)) a) = 0 ∧
      line j e ((shift 1 s).drop (x.bits - j.val)) a =
        flip (leftAct e x).word (line j e (s.drop (x.bits - j.val)) a) := by
  have hs' := drop_mem_states x hs
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := line_data (X := e) hs' a
  simp only [flux, parity, sign] at h₂ h₃ h₄ ⊢
  rw [word_leftAct, endState_padLeft _ (le_length x hs) (length_of_mem (line_mem hs' a)), h₁,
    total_map_padLeft, total_map_padLeft, total_map_padLeft,
    flip_map_padLeft, h₂, h₃, h₄, ← shift_drop, h₅]
  exact ⟨List.take_append_drop _ _, rfl, rfl, rfl, rfl⟩

theorem right_mem (hs : s ∈ states x.bits) (a : e.ι) :
    line i e (s.take i.val) a ∈ basis (rightAct e x).word s := by
  rw [basis_rightAct hs]; exact line_mem (take_mem_states x hs) a

theorem left_mem (hs : s ∈ states x.bits) (a : e.ι) :
    line j e (s.drop (x.bits - j.val)) a ∈ basis (leftAct e x).word s := by
  rw [basis_leftAct hs]; exact line_mem (drop_mem_states x hs) a

theorem exists_right (hs : s ∈ states x.bits) {p : List ℕ}
    (hp : p ∈ basis (rightAct e x).word s) : ∃ a, line i e (s.take i.val) a = p :=
  exists_line (take_mem_states x hs) (by rwa [basis_rightAct hs] at hp)

theorem exists_left (hs : s ∈ states x.bits) {p : List ℕ}
    (hp : p ∈ basis (leftAct e x).word s) : ∃ a, line j e (s.drop (x.bits - j.val)) a = p :=
  exists_line (drop_mem_states x hs) (by rwa [basis_leftAct hs] at hp)

variable (e x) in
/-- The half-braiding past an object. -/
noncomputable def halfBraiding : rightAct e x ≅ leftAct e x :=
  linkIso (T := e.ι) (u := fun s a => line i e (s.take i.val) a)
    (v := fun s a => line j e (s.drop (x.bits - j.val)) a)
    (fun _ hs a => ⟨hs, right_mem hs a, left_mem hs a,
      (right_data hs a).1.trans (left_data hs a).1.symm,
      (right_data hs a).2.1.trans (left_data hs a).2.1.symm,
      (right_data hs a).2.2.1.trans (left_data hs a).2.2.1.symm⟩)
    (fun _ hs a => ⟨right_mem hs a, (right_data hs a).2.2.2.2, (right_data hs a).2.2.2.1⟩)
    (fun _ hs a => ⟨left_mem hs a, (left_data hs a).2.2.2.2, (left_data hs a).2.2.2.1⟩)
    (fun _ hs => ⟨line_injective e (take_mem_states x hs), fun _ h => exists_right hs h⟩)
    fun _ hs => ⟨line_injective e (drop_mem_states x hs), fun _ h => exists_left hs h⟩

theorem toFun_halfBraiding (hs : s ∈ states x.bits) (a : e.ι) (q : List ℕ) :
    Mat.toFun (halfBraiding e x).hom s (line i e (s.take i.val) a) q =
      if line j e (s.drop (x.bits - j.val)) a = q then 1 else 0 :=
  toFun_linkIso hs a q

theorem halfBraiding_comp {U : Arrow x x} (g : leftAct e x ⟶ U) (hs : s ∈ states x.bits)
    (a : e.ι) (q : List ℕ) :
    Mat.toFun ((halfBraiding e x).hom ≫ g) s (line i e (s.take i.val) a) q =
      Mat.toFun g s (line j e (s.drop (x.bits - j.val)) a) q :=
  linkIso_hom_comp (U := U) g hs a q

theorem comp_halfBraiding {U : Arrow x x} (g : U ⟶ rightAct e x) (hs : s ∈ states x.bits)
    (p : List ℕ) (b : e.ι) :
    Mat.toFun (g ≫ (halfBraiding e x).hom) s p (line j e (s.drop (x.bits - j.val)) b) =
      Mat.toFun g s p (line i e (s.take i.val) b) := by
  rw [toFun_comp, Finset.sum_eq_single (line i e (s.take i.val) b)]
  · rw [toFun_halfBraiding hs, if_pos rfl, mul_one]
  · intro m hm hne
    obtain ⟨a, rfl⟩ := exists_right hs hm
    rw [toFun_halfBraiding hs, if_neg, mul_zero]
    exact fun h => hne (by rw [line_injective e (drop_mem_states x hs) h])
  · exact fun h => absurd (right_mem hs b) h

variable (e) in
/-- The exchange of the model past the values of the functor on the target side. -/
noncomputable def swapLeftHom {x y : (gray k).hom i j} (f : x ⟶ y) :=
  ((gray k).swapLeft ((superFun k j).obj e) f).hom

variable (e) in
/-- The exchange of a 1-morphism past the action on the target side. -/
noncomputable def exchangeLeft {x y : Obj k i j} (f : Arrow x y) :
    compArrow (leftAct e x) f ⟶ compArrow f (leftAct e y) :=
  swapLeftHom e (x := x) (y := y) f

variable (e) in
/-- The exchange of the model past the values of the functor on the source side. -/
noncomputable def swapRightHom {x y : (gray k).hom i j} (f : x ⟶ y) :=
  ((gray k).swapRight ((superFun k i).obj e) f).hom

variable (e) in
/-- The exchange of a 1-morphism past the action on the source side. -/
noncomputable def exchangeRight {x y : Obj k i j} (f : Arrow x y) :
    compArrow (rightAct e x) f ⟶ compArrow f (rightAct e y) :=
  swapRightHom e (x := x) (y := y) f

theorem halfBraiding_natural {y : Obj k i j} (F : Arrow x y) :
    whiskerRightMat (halfBraiding e x).hom F ≫ exchangeLeft e F =
      exchangeRight e F ≫ whiskerLeftMat F (halfBraiding e y).hom := by
  refine hom_ext' fun s p q hc => ?_
  have hs := hc.1
  obtain ⟨p₁, c, rfl, -, hp, hcF⟩ := exists_split hc.2.1
  obtain ⟨a, rfl⟩ := exists_right hs hp
  rw [(right_data hs a).1] at hcF
  obtain ⟨hF, hF'⟩ := F.respects s hs c hcF
  have hs' : endState F.word s c ∈ states y.bits := endState_mem_states F hs hcF
  have hd : line i e (s.take i.val) a =
      line i e ((endState F.word s c).take i.val) a := by rw [hF]
  have hv : line j e ((endState F.word s c).drop (y.bits - j.val)) a =
      flipBy (flux F.word c) (superArrow j e).word (line j e (s.drop (x.bits - j.val)) a) := by
    rw [hF', line_shift (drop_mem_states x hs)]
  have hmF : c ++ line i e ((endState F.word s c).take i.val) a ∈
      basis (compArrow F (rightAct e y)).word s :=
    (append_mem_basis (length_of_mem hcF)).2 ⟨hcF, right_mem hs' a⟩
  have hmL : line j e (s.drop (x.bits - j.val)) a ++ c ∈
      basis (compArrow (leftAct e x) F).word s := by
    refine (append_mem_basis (length_of_mem (left_mem hs a))).2 ⟨left_mem hs a, ?_⟩
    rw [(left_data hs a).1]; exact hcF
  obtain ⟨hi₁, hi₂, hi₃, hi₄, -⟩ := line_data (X := e) (take_mem_states x hs) a
  obtain ⟨hj₁, hj₂, hj₃, hj₄, -⟩ := line_data (X := e) (drop_mem_states x hs) a
  have hsr : ∀ m, Mat.toFun (k := k)
      (exchangeRight e F) s
        (line i e (s.take i.val) a ++ c) m =
      if c ++ line i e (s.take i.val) a = m then unitSign k (par e a * parity F.word c) else 0 := by
    intro m
    refine (toFun_swapRight (k := k) F ((superFun k i).obj e) hs m ?_ ?_).trans ?_
    · have h := right_mem hs a; rwa [word_rightAct] at h
    · have h : c ∈ basis F.word (endState (rightAct e x).word s (line i e (s.take i.val) a)) := by
        rw [(right_data hs a).1]; exact hcF
      rwa [word_rightAct] at h
    · change (if flipBy (flux (superArrow i e).word _) F.word c ++ _ = m then
        unitSign k (flux (superArrow i e).word _ * _ + parity (superArrow i e).word _ * _) else 0) =
        _
      rw [hi₂, hi₃, zero_mul, zero_add]
      rfl
  have hsl : ∀ m, Mat.toFun (k := k)
      (exchangeLeft e F) s
        (line j e (s.drop (x.bits - j.val)) a ++ c) m =
      if c ++ line j e ((endState F.word s c).drop (y.bits - j.val)) a = m then
        unitSign k (par e a * parity F.word c) else 0 := by
    intro m
    refine (toFun_swapLeft (k := k) F ((superFun k j).obj e) hs m ?_ ?_).trans ?_
    · have h := left_mem hs a; rwa [word_leftAct] at h
    · have h : c ∈ basis F.word
          (endState (leftAct e x).word s (line j e (s.drop (x.bits - j.val)) a)) := by
        rw [(left_data hs a).1]; exact hcF
      rwa [word_leftAct] at h
    · rw [hv]
      change (if c ++ flipBy _ (superArrow j e).word _ = m then
        unitSign k (_ * sign (superArrow j e).word _ + _ * parity (superArrow j e).word _) else 0) =
        _
      rw [hj₃, hj₄, mul_zero, zero_add, mul_comm]
  rw [toFun_comp_single _ q hmL (fun m hm => toFun_whiskerRight_single (halfBraiding e x).hom F
      (length_of_mem (right_mem hs a)) (by rw [(right_data hs a).1]; exact hcF)
      (fun b _ => toFun_halfBraiding hs a b) (length_of_mem (left_mem hs a)) m hm),
    toFun_comp_single _ q hmF (fun m _ => (hsr m).trans (by rw [hd])), one_mul,
    toFun_whiskerLeft_single F (halfBraiding e y).hom hs hcF
      (fun b _ => toFun_halfBraiding hs' a b) q hc.2.2.1]
  refine (hsl q).trans ?_
  rw [mul_ite, mul_one, mul_zero]

theorem halfBraiding_tensor {y : Obj k j l} {V₀ : Arrow (tensorObj x y) (tensorObj x y)}
    {V₃ : Arrow (tensorObj x y) (tensorObj x y)}
    (h₀ : V₀ = rightAct e (tensorObj x y)) (h₃ : leftAct e (tensorObj x y) = V₃)
    (e₁ : rightAct e (tensorObj x y) = rightArrow y (rightAct e x))
    (e₂ : rightArrow y (leftAct e x) = leftArrow x (rightAct e y))
    (e₃ : leftArrow x (leftAct e y) = leftAct e (tensorObj x y)) :
    eqToHom h₀ ≫ (halfBraiding e (tensorObj x y)).hom ≫ eqToHom h₃ =
      eqToHom (h₀.trans e₁) ≫ rightMat y (halfBraiding e x).hom ≫ eqToHom e₂ ≫
        leftMat x (halfBraiding e y).hom ≫ eqToHom (e₃.trans h₃) := by
  subst h₀; subst h₃
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine hom_ext' fun s p q hc => ?_
  have hs := hc.1
  obtain ⟨a, rfl⟩ := exists_right hs hc.2.1
  obtain ⟨b, rfl⟩ := exists_left hs hc.2.2.1
  have hl := mem_states.1 hs
  have hxj := x.right_le
  have hyj := y.left_le
  have hxi := x.left_le
  have hyl := y.right_le
  have hsx : s.take x.bits ∈ states x.bits :=
    mem_states.2 (by rw [List.length_take, hl, bits_tensorObj_right]; omega)
  have hsy : s.drop (x.bits - j.val) ∈ states y.bits :=
    mem_states.2 (by rw [List.length_drop, hl, bits_tensorObj_left]; omega)
  have hu : (s.take x.bits).take i.val = s.take i.val := by
    rw [List.take_take, Nat.min_eq_left hxi]
  have hv : (s.drop (x.bits - j.val)).drop (y.bits - l.val) =
      s.drop ((tensorObj x y).bits - l.val) := by
    rw [List.drop_drop, padded_left]
  have hm : (s.take x.bits).drop (x.bits - j.val) = (s.drop (x.bits - j.val)).take j.val := by
    rw [List.drop_take, Nat.sub_sub_self hxj]
  rw [toFun_halfBraiding hs, toFun_chain₂]
  rw [Finset.sum_eq_single (line j e ((s.take x.bits).drop (x.bits - j.val)) a)]
  · change _ = (if s ∈ _ then _ else _) * (if s ∈ _ then _ else _)
    rw [if_pos hs, if_pos hs, ← hu, toFun_halfBraiding hsx, if_pos rfl, one_mul, hm,
      toFun_halfBraiding hsy, hv]
  · intro m _ hne
    change (if s ∈ _ then _ else _) * _ = 0
    rw [if_pos hs, ← hu, toFun_halfBraiding hsx, if_neg fun h => hne h.symm, zero_mul]
  · intro hn
    refine absurd ?_ hn
    change _ ∈ basis ((leftAct e x).word.map (padRight (y.bits - j.val))) s
    rw [basis_padRight _ (leftAct e x).typed (by rw [hl, bits_tensorObj_right])]
    exact left_mem hsx a

theorem halfBraiding_natural_hom {e' : SV k} (f : e ⟶ e') {A : rightAct e x ⟶ rightAct e' x}
    {B : leftAct e x ⟶ leftAct e' x}
    (hA : ∀ s ∈ states x.bits, Mat.toFun A s = Mat.toFun (superMap i f) (s.take i.val))
    (hB : ∀ s ∈ states x.bits,
      Mat.toFun B s = Mat.toFun (superMap j f) (s.drop (x.bits - j.val))) :
    A ≫ (halfBraiding e' x).hom = (halfBraiding e x).hom ≫ B := by
  refine hom_ext' fun s p q hc => ?_
  have hs := hc.1
  obtain ⟨a, rfl⟩ := exists_right hs hc.2.1
  obtain ⟨b, rfl⟩ := exists_left hs hc.2.2.1
  rw [comp_halfBraiding A hs, halfBraiding_comp B hs, hA s hs, hB s hs,
    toFun_superMap f (take_mem_states x hs), toFun_superMap f (drop_mem_states x hs)]

theorem halfBraiding_monoidal {e' : SV k} {L₁ L₂ : Arrow x x}
    (e₁ : L₁ = compArrow (rightAct e x) (rightAct e' x))
    (e₂ : compArrow (leftAct e x) (leftAct e' x) = L₂)
    {A : L₁ ⟶ rightAct (e ⊗ e') x} {B : L₂ ⟶ leftAct (e ⊗ e') x}
    (hA : ∀ s ∈ states x.bits, Mat.toFun A s = Mat.toFun (tensorator i e e').hom (s.take i.val))
    (hB : ∀ s ∈ states x.bits,
      Mat.toFun B s = Mat.toFun (tensorator j e e').hom (s.drop (x.bits - j.val))) :
    A ≫ (halfBraiding (e ⊗ e') x).hom =
      eqToHom e₁ ≫ whiskerRightMat (halfBraiding e x).hom (rightAct e' x) ≫
        whiskerLeftMat (leftAct e x) (halfBraiding e' x).hom ≫ eqToHom e₂ ≫ B := by
  subst e₁; subst e₂
  simp only [eqToHom_refl, Category.id_comp]
  refine hom_ext' fun s p q hc => ?_
  have hs := hc.1
  obtain ⟨p₁, p₂, rfl, -, hp₁, hp₂⟩ := exists_split hc.2.1
  obtain ⟨a, rfl⟩ := exists_right hs hp₁
  rw [(right_data hs a).1] at hp₂
  obtain ⟨b, rfl⟩ := exists_right hs hp₂
  obtain ⟨t, rfl⟩ := exists_left hs hc.2.2.1
  have hb' : line i e' (s.take i.val) b ∈ basis (rightAct e' x).word
      (endState (rightAct e x).word s (line i e (s.take i.val) a)) := by
    rw [(right_data hs a).1]; exact right_mem hs b
  have hb'' : ∀ m ∈ basis (leftAct e' x).word
      (endState (leftAct e x).word s (line j e (s.drop (x.bits - j.val)) a)),
      Mat.toFun (halfBraiding e' x).hom
        (endState (leftAct e x).word s (line j e (s.drop (x.bits - j.val)) a))
        (line i e' (s.take i.val) b) m =
      if line j e' (s.drop (x.bits - j.val)) b = m then 1 else 0 := by
    intro m _
    rw [(left_data hs a).1, toFun_halfBraiding hs]
  have hm₁ : line j e (s.drop (x.bits - j.val)) a ++ line i e' (s.take i.val) b ∈
      basis (compArrow (leftAct e x) (rightAct e' x)).word s :=
    (append_mem_basis (length_of_mem (left_mem hs a))).2
      ⟨left_mem hs a, by rw [(left_data hs a).1]; exact right_mem hs b⟩
  have hm₂ : line j e (s.drop (x.bits - j.val)) a ++ line j e' (s.drop (x.bits - j.val)) b ∈
      basis (compArrow (leftAct e x) (leftAct e' x)).word s :=
    (append_mem_basis (length_of_mem (left_mem hs a))).2
      ⟨left_mem hs a, by rw [(left_data hs a).1]; exact left_mem hs b⟩
  rw [comp_halfBraiding A hs, hA s hs, toFun_tensorator (take_mem_states x hs),
    toFun_comp_single _ _ hm₁ (fun m hm => toFun_whiskerRight_single (halfBraiding e x).hom
      (rightAct e' x) (length_of_mem (right_mem hs a)) hb'
      (fun c _ => toFun_halfBraiding hs a c) (length_of_mem (left_mem hs a)) m hm),
    toFun_comp_single _ _ hm₂ (fun m hm => toFun_whiskerLeft_single (leftAct e x)
      (halfBraiding e' x).hom hs (left_mem hs a) hb'' m hm),
    one_mul, one_mul, hB s hs, toFun_tensorator (drop_mem_states x hs)]

variable (k) in
/-- The central functor of super vector spaces to the two-vertex model. -/
noncomputable def central : (gray k).CentralFunctor (SV k) where
  fn := superFun k
  braided := superFunBraided k
  linear := superFun_linear
  halfBraiding e {_ _} x := halfBraiding e x
  natural e {_ _} {_ _} f := halfBraiding_natural f
  tensor e {_ _ _} x y := by
    have h := halfBraiding_tensor (e := e) (x := x) (y := y) rfl rfl
      ((gray k).actRight_tensor x y _) ((gray k).act_middle x y _)
      ((gray k).actLeft_tensor x y _).symm
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h
  natural_hom {_ _} f {_ _} x :=
    halfBraiding_natural_hom f (fun _ hs => toFun_actRight x ((superFun k _).map f) hs)
      fun _ hs => toFun_actLeft x ((superFun k _).map f) hs
  monoidal e e' {_ _} x :=
    halfBraiding_monoidal ((gray k).actRight_comp x _ _) ((gray k).actLeft_comp x _ _).symm
      (fun _ hs => toFun_actRight x _ hs) fun _ hs => toFun_actLeft x _ hs

variable (k) in
/-- The two-vertex model over super vector spaces. -/
noncomputable def centralCat : CentralCat.{u, u} k (Fin 2) (SuperVec k).1 :=
  ⟨gray k, central k⟩

end ShortProofs.HigherFusion.TwoVertex
