import Canon.Lyubashenko.Proofs.Bichrome.CircleEvaluation
import Canon.Lyubashenko.Proofs.Bichrome.EncircledCurl
import Canon.Lyubashenko.Proofs.Bichrome.NoCoupon
import Canon.Lyubashenko.Proofs.Bichrome.ReadsAs
import Canon.Lyubashenko.Proofs.Bichrome.Value

/-!
# A kinked red circle round a bundle is blown down

Where a bundle of a word with red and blue colours is encircled by a red circle with a curl, the
value is the scalar of the kinked circle times the value of the word in which the bundle has a full
turn of the opposite sign.

## Main results

* `Lyubashenko.Bichrome.fit_kinkedCircle`, `Lyubashenko.Bichrome.zv_kinkedCircle`: the circle read.
* `Lyubashenko.Bichrome.related_kinkedCircle`: the two middles are related.
* `Lyubashenko.Bichrome.value_kinkedCircle`: the values.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein.RibbonLevel Generator

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Lists

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

theorem map_liftNoCoupon_curlWord (a : TangleEnd κ) (o : Bool) :
    (curlWord (Coupon := NoCoupon κ) a o).map (Slice.liftNoCoupon (Coupon := Coupon)) =
      curlWord a o :=
  rfl

/-- The circle above its minimum. -/
abbrev circleTail (o : Bool) (s : List (TangleEnd κ)) (c : κ) (r : List (TangleEnd κ)) :
    List (Slice κ Coupon) :=
  ((circlePassages o s c).map (Slice.whisker · [] r) ++
      (curlWord (c, true) o).map (Slice.whisker · s ((c, false) :: r))) ++
    [⟨s, .cap (c, true), r⟩]

theorem kinkedCircleWord_whisker (o : Bool) (s : List (TangleEnd κ)) (c : κ)
    (r : List (TangleEnd κ)) :
    (kinkedCircleWord (Coupon := Coupon) o s c o).map (Slice.whisker · [] r) =
      ⟨s, .cup (c, true), r⟩ :: circleTail o s c r := by
  simp [kinkedCircleWord, curlAt, circleTail, Function.comp_def, Slice.whisker]

/-- A line in one colour fits every pairing of its ends. -/
theorem fit_of_forall_eq {g : List Ev} {L : List (TangleEnd κ)} {z : κ}
    (hV : Valid g (L.map Prod.snd)) (h : ∀ a ∈ L, a.1 = z) : Fit (mate g) L := fun n hn => by
  have hlt : mate g n < L.length := by simpa using hV.mate.lt n (by simpa using hn)
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hn]
  simp [h _ (List.getElem_mem hlt), h _ (List.getElem_mem hn)]

theorem map_liftNoCoupon_fullTurnWord (o : Bool) (s : List (TangleEnd κ)) :
    (fullTurnWord (Coupon := NoCoupon κ) o s).map (Slice.liftNoCoupon (Coupon := Coupon)) =
      fullTurnWord o s := by
  have h : ∀ r : List (TangleEnd κ), (curlsEachWord (Coupon := NoCoupon κ) o r).map
      (Slice.liftNoCoupon (Coupon := Coupon)) = curlsEachWord o r := by
    intro r
    induction r with
    | nil => rfl
    | cons a r ih =>
      simp only [curlsEachWord, List.map_append, map_liftNoCoupon_whisker, ih,
        map_liftNoCoupon_curlWord]
  simp only [fullTurnWord, List.map_append, h, map_liftNoCoupon_halfTurnWord]

theorem map_liftNoCoupon_kinkedCircleWord (o : Bool) (s : List (TangleEnd κ)) (c : κ) (p : Bool) :
    (kinkedCircleWord (Coupon := NoCoupon κ) o s c p).map (Slice.liftNoCoupon (Coupon := Coupon)) =
      kinkedCircleWord o s c p := by
  simp only [kinkedCircleWord, curlAt, circlePassages, List.cons_append, List.map_append,
    List.map_cons, map_liftNoCoupon_whisker, map_liftNoCoupon_braidWord]
  rfl

theorem isPath_kinkedCircleWord (o : Bool) (s : List (TangleEnd κ)) (c : κ)
    (r : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon) (s ++ r) ((kinkedCircleWord o s c o).map (Slice.whisker · [] r))
      (s ++ r) := by
  have h : IsPath (Coupon := Coupon) s (kinkedCircleWord o s c o) s := by
    refine IsPath.append (t := s ++ [(c, true), (c, false)]) ⟨by simp [Slice.src, Generator.src],
      by simpa [Slice.tgt, Generator.tgt, TangleEnd.flip] using isPath_circlePassages o s c⟩
      (IsPath.append ((isPath_curlWord (Coupon := Coupon) (c, true) o).whisker s [(c, false)]) ?_)
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  simpa using h.whisker [] r

theorem isSeparated_kinkedCircleWord (red : κ → Prop) (o : Bool) (s : List (TangleEnd κ)) (c : κ)
    (r : List (TangleEnd κ)) :
    IsSeparated red ((kinkedCircleWord (Coupon := Coupon) o s c o).map (Slice.whisker · [] r)) := by
  rw [← map_liftNoCoupon_kinkedCircleWord, ← map_liftNoCoupon_whisker]
  exact isSeparated_map_liftNoCoupon red _

end Lists

section Circle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}

/-- The circle above its minimum reads as that circle in any colours. -/
theorem readsAs_circleTail (o : Bool) {c X : C} (hc : red c) {s r s' r' : List (TangleEnd C)}
    (hs : s'.length = s.length) (hr : r'.length = r.length) :
    ReadsAs j α red (circleTail o s c r) (s' ++ (X, true) :: (X, false) :: r')
      (circleTail o s' X r') (s' ++ r') := by
  have h₁ := readsAs_cupFree (j := j) (α := α) (red := red)
    (G := (circlePassages o s c).map (Slice.whisker · [] r))
    (G' := (circlePassages o s' X).map (Slice.whisker · [] r'))
    (L := s' ++ (X, true) :: (X, false) :: r') (T := s' ++ (X, true) :: (X, false) :: r')
    (((cupFree_braidWord _ _ _).map_whisker _ _).append
      ((cupFree_braidWord _ _ _).map_whisker _ _) |>.map_whisker _ _)
    (((cupFree_braidWord _ _ _).map_whisker _ _).append
      ((cupFree_braidWord _ _ _).map_whisker _ _) |>.map_whisker _ _)
    (by
      simp only [circlePassages, List.map_append, evs_append, evs_map_whisker_right]
      rw [evs_braidWord_congr o hs.symm (t := [(c, true)]) (t' := [(X, true)]) rfl,
        evs_braidWord_congr o (s := [(c, true)]) (s' := [(X, true)]) rfl hs.symm])
    (by simpa using (isPath_circlePassages o s' X).whisker [] r')
  have h₂ := readsAs_curlWord (j := j) (α := α) (red := red) (a := (c, true)) (a' := (X, true)) o
    rfl (fun h => absurd hc h) (l := s) (r := (c, false) :: r) (l' := s') (r' := (X, false) :: r')
    hs (by simp [hr])
  have h₃ := readsAs_cupFree (j := j) (α := α) (red := red)
    (G := [⟨s, .cap (c, true), r⟩]) (G' := [⟨s', .cap (X, true), r'⟩])
    (L := s' ++ (X, true) :: (X, false) :: r') (T := s' ++ r')
    (by simp [CupFree]) (by simp [CupFree]) (by simp [evs, evOf, hs])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip])
  have h := (h₁.append h₂).append h₃
  simp only [List.map_append, map_liftNoCoupon_whisker, map_liftNoCoupon_braidWord] at h
  simp only [circleTail, circlePassages, List.map_append]
  exact h

/-- The events of the circle above its minimum. -/
def tailEvs (o : Bool) (s : List (TangleEnd C)) (c : C) (r : List (TangleEnd C)) : List Ev :=
  evs (circleTail (Coupon := NoCoupon C) o s c r)

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem nf_circleTail (o : Bool) {c : C} (hc : red c) (s r : List (TangleEnd C)) :
    nf red (circleTail (Coupon := Box C) o s c r) = ⟨[], [], circleTail o s c r⟩ := by
  rw [← nf_lift (Coupon := Box C) (red := red) (w := circleTail o s c r) fun z hz a ha => ?_]
  · simp only [circleTail, circlePassages, List.map_append, map_liftNoCoupon_whisker,
      map_liftNoCoupon_braidWord, map_liftNoCoupon_curlWord]
    rfl
  · have hw : ∀ {z} {o' : Bool} {σ τ l₁ r₁ l₂ r₂ : List (TangleEnd C)},
        z ∈ ((braidWord (Coupon := NoCoupon C) o' σ τ).map (Slice.whisker · l₁ r₁)).map
          (Slice.whisker · l₂ r₂) → ∀ b, z.gen ≠ .cup b := fun hz b =>
      ((cupFree_braidWord _ _ _).map_whisker _ _).map_whisker _ _ _ hz b
    simp only [circleTail, circlePassages, List.map_append, List.mem_append, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ((hz | hz) | rfl | rfl | rfl) | rfl
    · exact absurd ha (hw hz a)
    · exact absurd ha (hw hz a)
    all_goals simp [Slice.whisker] at ha
    subst ha
    exact hc

/-- The circle closes on itself. -/
theorem mate_circleTail (o : Bool) {c : C} (hc : red c) {Z : C} (hZ : ¬ red Z)
    {s r R : List (TangleEnd C)} {g : List Ev} (hg : Valid g ((s ++ r ++ R).map Prod.snd)) :
    mate (tailEvs o s c r ++ g) s.length = s.length + 1 := by
  let zl : List (TangleEnd C) → List (TangleEnd C) := fun l => l.map fun a => (Z, a.2)
  have h := readsAs_circleTail (j := fun X => 𝟙 _ ≫ (0 : (Xᘁ : C) ⊗ X ⟶ 𝟙_ C)) (α := 𝟙 (𝟙_ C))
    (red := red) o (X := c) hc (s := s) (r := r) (s' := zl s) (r' := zl r) (by simp [zl])
    (by simp [zl])
  have hg' : Valid g ((zl s ++ zl r ++ zl R).map Prod.snd) := by
    simpa [zl, Function.comp_def] using hg
  have hv := h.valid g (zl R) hg'
  have hf := (h.fit g (zl R) hg').2 (fit_of_forall_eq hg' (z := Z) (by
    simp only [zl, List.mem_append, List.mem_map]
    rintro a ((⟨b, _, rfl⟩ | ⟨b, _, rfl⟩) | ⟨b, _, rfl⟩) <;> rfl))
  rw [nf_circleTail o hc] at hv hf
  simp only [List.nil_append] at hv hf
  replace hv : Valid (tailEvs o s c r ++ g)
      ((zl s ++ (c, true) :: (c, false) :: (zl r ++ zl R)).map Prod.snd) := by
    rwa [show zl s ++ (c, true) :: (c, false) :: zl r ++ zl R =
      zl s ++ (c, true) :: (c, false) :: (zl r ++ zl R) by simp] at hv
  replace hf : Fit (mate (tailEvs o s c r ++ g))
      (zl s ++ (c, true) :: (c, false) :: (zl r ++ zl R)) := by
    rwa [show zl s ++ (c, true) :: (c, false) :: zl r ++ zl R =
      zl s ++ (c, true) :: (c, false) :: (zl r ++ zl R) by simp] at hf
  have h := mate_eq_succ_of_fit hv hf fun b hb e => hZ ?_
  · simpa [zl] using h
  simp only [zl, List.mem_append, List.mem_map] at hb
  rcases hb with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;>
    exact (show Z = c from e).symm ▸ hc

/-- Colours fit below the circle as they fit above. -/
theorem fit_kinkedCircle (o : Bool) {c Z : C} (hc : red c) (hZ : ¬ red Z)
    {s r s' r' R : List (TangleEnd C)} {g : List Ev} (hs : Recoloured red s s')
    (hr : Recoloured red r r') (hg : Valid g ((s' ++ r' ++ R).map Prod.snd)) :
    Fit (mate (.cup s.length true :: (tailEvs o s c r ++ g))) (s' ++ r' ++ R) ↔
      Fit (mate g) (s' ++ r' ++ R) := by
  have h := readsAs_circleTail (j := fun X => 𝟙 _ ≫ (0 : (Xᘁ : C) ⊗ X ⟶ 𝟙_ C)) (α := 𝟙 (𝟙_ C))
    (red := red) o (X := c) hc (s := s) (r := r) (s' := s') (r' := r') hs.length_eq hr.length_eq
  have hv := h.valid g R hg
  have hf := h.fit g R hg
  rw [nf_circleTail o hc] at hv hf
  simp only [List.nil_append] at hv hf
  replace hv : Valid (tailEvs o s c r ++ g) ((s' ++ (c, true) :: (c, false) :: r' ++ R).map
    Prod.snd) := hv
  replace hf : Fit (mate (tailEvs o s c r ++ g)) (s' ++ (c, true) :: (c, false) :: r' ++ R) ↔
    Fit (mate g) (s' ++ r' ++ R) := hf
  have hm := mate_circleTail o hc hZ (s := s) (r := r) (R := R) (g := g)
    (by simpa [hs.map_snd, hr.map_snd] using hg)
  have hins : insert2 (s' ++ r' ++ R) s.length (c, true) (c, !true) =
      s' ++ (c, true) :: (c, false) :: r' ++ R := by
    rw [List.append_assoc, ← hs.length_eq, insert2_append]
    simp
  have hvi : Valid (tailEvs o s c r ++ g)
      ((insert2 (s' ++ r' ++ R) s.length (c, true) (c, !true)).map Prod.snd) := hins ▸ hv
  have hi : s.length ≤ (s' ++ r' ++ R).length := by simp [hs.length_eq]
  refine ⟨fun h => hf.1 ?_, fun hg => ?_⟩
  · rw [← hins]
    refine h.insert2_close true c hi hm ?_
    simpa [insert2, List.map_take, List.map_drop] using hvi
  · exact fit_cup hi hvi (hins ▸ hf.2 hg)

variable (j α) in
/-- The circle is the element put in, read through a form that restricts to the circles. -/
theorem zv_kinkedCircle (hj : IsRightDualCoend F j) (o : Bool) {c Z : C} (hc : red c)
    (hZ : ¬ red Z) {s r s' r' R : List (TangleEnd C)} {g : List Ev} (hs : Recoloured red s s')
    (hr : Recoloured red r r') (hg : Valid g ((s' ++ r' ++ R).map Prod.snd))
    (hf : Fit (mate g) (s' ++ r' ++ R)) {Φ : lineObj s' ⊗ F ⟶ lineObj s'}
    (hΦ : ∀ U : C, lineObj s' ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ≫ Φ =
      (α_ (lineObj s') U (Uᘁ : C)).inv ≫ circleBody o (lineObj s') U ▷ (Uᘁ : C) ≫
        (α_ (lineObj s') U (Uᘁ : C)).hom ≫ lineObj s' ◁ pivotalEvaluation U ≫
          (ρ_ (lineObj s')).hom) :
    zv j α (.cup s.length true :: (tailEvs o s c r ++ g)) (s' ++ r' ++ R) =
      pullW ([pointS s' [] α, ⟨[], .coupon (formBox s' Φ), []⟩].map
        (Slice.whisker · [] (r' ++ R))) (zv j α g) (s' ++ r' ++ R) := by
  have hm := mate_circleTail o hc hZ (s := s) (r := r) (R := R) (g := g)
    (by simpa [hs.map_snd, hr.map_snd] using hg)
  rw [← hs.length_eq] at hm ⊢
  refine eq_of_line_eq (List.append_assoc s' r' R) ?_
  rw [zv_cup_close hj _ true s' (r' ++ R) hm
    (H := pullW [⟨[], .coupon (formBox s' Φ), r' ++ R⟩] (zv j α g)) ?_]
  · simp [pointS, Slice.whisker, formBox]
  intro X
  have h := readsAs_circleTail (j := j) (α := α) (red := red) o (X := X) hc (s := s) (r := r)
    (s' := s') (r' := r') hs.length_eq hr.length_eq
  have e := h.value g R hg hf
  rw [nf_circleTail o hc] at e
  simp only [List.map_nil, pullW_nil] at e
  refine Eq.symm ((eq_of_line_eq (show s' ++ (pairLine true X X ++ (r' ++ R)) =
    s' ++ (X, true) :: (X, false) :: r' ++ R by simp) e).trans ?_)
  have hS := same_circleForm_leg o s' hΦ X
  have e' := pullW_eq_of_evalEq hS [] (r' ++ R)
    (L := s' ++ (pairLine true X X ++ (r' ++ R))) (t := s' ++ (r' ++ R)) (t' := s' ++ (r' ++ R))
    (by simp [IsPath, legS, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (by simpa [circleTail, circlePassages, Function.comp_def, Slice.whisker_whisker,
      Slice.whisker, List.append_assoc] using h.path.whisker [] R) (zv j α g)
  refine Eq.trans ?_ e'.symm |>.trans ?_
  · simp [circleTail, circlePassages, Function.comp_def, Slice.whisker, List.append_assoc]
  · simp [legS, Slice.whisker]

end Circle

section Scalar

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}

omit [BraidedCategory C] [Canon.RibbonCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem nf_scalar (δ : k) (l r : List (TangleEnd C)) :
    nf red [(⟨l, .coupon (scalarBox δ), r⟩ : Sl C)] =
      ⟨[], [⟨[], .coupon (scalarBox δ), []⟩], []⟩ := by
  rw [nf_singleton, low_of_keep_none rfl]
  simp [carryWord, block, blockWord, Generator.src, Generator.tgt, dualEnds, capsWord, cupsWord,
    braidWord_nil_right]

/-- The scalar beside a line multiplies. -/
theorem eval_scalarSlice (δ : k) (E : List (TangleEnd C)) :
    (⟨[], .coupon (scalarBox δ), E⟩ : Sl C).eval id boxMap = δ • 𝟙 (lineObj E) := by
  simp [Slice.eval, padEnds, Generator.eval, boxMap, scalarBox, Slice.src, Generator.src,
    Generator.tgt]
  erw [MonoidalLinear.smul_whiskerRight]
  simp
  rfl

/-- A scalar coupon multiplies the value. -/
theorem value_scalar (δ : k) {I : ObjectProperty C}
    (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) {b W : List (Sl C)}
    {l r : List (TangleEnd C)} (hb : IsPath [] b (l ++ r)) (hW : IsPath (l ++ r) W [])
    (sb : IsSeparated red b) (sW : IsSeparated red W) :
    value j α red (fun P f => t P f) (b ++ (⟨l, .coupon (scalarBox δ), r⟩ :: W)) =
      δ * value j α red (fun P f => t P f) (b ++ W) := by
  have rb := reads_nf hb sb
  have rW := reads_nf hW sW
  have hnf : nf red (b ++ (⟨l, .coupon (scalarBox δ), r⟩ :: W)) =
      ⟨(nf red (b ++ W)).ends, (nf red W).vec ++ (⟨[], .coupon (scalarBox δ), (nf red W).ends⟩ ::
        (nf red b).vec.map (Slice.whisker · [] (nf red W).ends)), (nf red (b ++ W)).word⟩ := by
    rw [← List.singleton_append (l := W), nf_append, nf_append, nf_scalar, nf_append]
    simp [Normal.below, Slice.whisker]
  have hnf₀ : (nf red (b ++ W)).vec =
      (nf red W).vec ++ (nf red b).vec.map (Slice.whisker · [] (nf red W).ends) := by
    simp [nf_append, Normal.below]
  have hends : (nf red (b ++ W)).ends = (nf red b).ends ++ (nf red W).ends := by
    simp [nf_append, Normal.below]
  set B := (nf red W).ends
  have pA : IsPath [] (nf red W).vec B := rW.vec
  have ps : IsPath B [(⟨[], .coupon (scalarBox δ), B⟩ : Sl C)] B := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pB : IsPath B ((nf red b).vec.map (Slice.whisker · [] B)) (nf red (b ++ W)).ends := by
    rw [hends]
    simpa using rb.vec.whisker [] B
  have gen : ∀ (U : List (Sl C)) (N : Normal C (Box C)), nf red U = N →
      ∀ (p : IsPath [] N.vec N.ends) (q : I (lineObj N.ends)),
        value j α red (fun P f => t P f) U =
          t ⟨lineObj N.ends, q⟩ (zv j α (evs N.word) N.ends ≫ evalPath id boxMap N.vec p) := by
    rintro U N rfl p q
    rw [value, dif_pos ⟨p, q⟩]
  by_cases hI : I (lineObj (nf red (b ++ W)).ends)
  swap
  · rw [value, dif_neg fun h => hI ?_, value, dif_neg fun h => hI h.2, mul_zero]
    simpa [hnf] using h.2
  rw [gen _ _ hnf (pA.append (ps.append pB)) hI,
    gen _ _ rfl (by rw [hnf₀]; exact pA.append pB) hI, ← smul_eq_mul, ← map_smul]
  refine congrArg (t _) ?_
  refine Eq.trans ?_ (Linear.comp_smul _ _ _ _ _ _)
  refine congrArg (_ ≫ ·) ?_
  refine (evalPath_append id boxMap pA (ps.append pB) _).trans ?_
  refine Eq.trans ?_ (congrArg (δ • ·) ((evalPath_append id boxMap pA pB (pA.append pB)).symm.trans
    (evalPath_heq_eq id boxMap hnf₀.symm (pA.append pB)).symm))
  refine Eq.trans ?_ (Linear.comp_smul _ _ _ _ _ _)
  refine congrArg (_ ≫ ·) ?_
  refine (evalPath_append id boxMap ps pB _).trans ?_
  rw [show evalPath id boxMap _ ps = δ • 𝟙 (lineObj B) by
    simp only [evalPath, eval_scalarSlice]
    exact (Category.id_comp _).trans (Category.comp_id _)]
  rw [Linear.smul_comp, Category.id_comp]

/-- The circle's middle and the scalar with the full turn are related below every upper part. -/
theorem related_kinkedCircle (hj : IsRightDualCoend F j) (o : Bool) {c Z : C} (hc : red c)
    (hZ : ¬ red Z) {s r : List (TangleEnd C)} {a : List (Sl C)} (ha : IsPath (s ++ r) a [])
    (sa : IsSeparated red a) {δ : k}
    (hΦ : ∀ A : C, ∃ Φ : A ⊗ F ⟶ A,
      (∀ U : C, A ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ≫ Φ =
        (α_ A U (Uᘁ : C)).inv ≫ circleBody o A U ▷ (Uᘁ : C) ≫ (α_ A U (Uᘁ : C)).hom ≫
          A ◁ pivotalEvaluation U ≫ (ρ_ A).hom) ∧
      A ◁ α ≫ Φ = δ • ((ρ_ A).hom ≫ kinkMap (!o) A))
    (su : IsSeparated red (⟨[], .coupon (scalarBox δ), s ++ r⟩ ::
      (fullTurnWord (!o) s).map (Slice.whisker · [] r) : List (Sl C))) :
    Related j α red (s ++ r) (nf red a).ends
      (nf red ((kinkedCircleWord o s c o).map (Slice.whisker · [] r) ++ a)).ends
      (nf red ((⟨[], .coupon (scalarBox δ), s ++ r⟩ ::
        (fullTurnWord (!o) s).map (Slice.whisker · [] r)) ++ a)).ends
      ((nf red ((kinkedCircleWord o s c o).map (Slice.whisker · [] r))).vec.map
        (Slice.whisker · [] (nf red a).ends))
      ((nf red (⟨[], .coupon (scalarBox δ), s ++ r⟩ ::
        (fullTurnWord (!o) s).map (Slice.whisker · [] r) : List (Sl C))).vec.map
        (Slice.whisker · [] (nf red a).ends))
      (nf red ((kinkedCircleWord o s c o).map (Slice.whisker · [] r) ++ a)).word
      (nf red ((⟨[], .coupon (scalarBox δ), s ++ r⟩ ::
        (fullTurnWord (!o) s).map (Slice.whisker · [] r)) ++ a)).word := by
  set R := (nf red a).ends with hR
  set g := evs (nf red a).word with hg
  have hu₁ := isPath_kinkedCircleWord (Coupon := Box C) o s c r
  have n₁ : nf red ((kinkedCircleWord o s c o).map (Slice.whisker · [] r)) =
      (⟨[], [], ⟨s, .cup (c, true), r⟩ :: circleTail o s c r⟩ : Normal C (Box C)) := by
    rw [kinkedCircleWord_whisker, nf, nf_circleTail o hc,
      low_of_keep (x := (⟨s, .cup (c, true), r⟩ : Sl C)) (g := .cup (c, true)) (by simp [keep, hc])]
    simp [Normal.below]
  have su₁ := isSeparated_kinkedCircleWord (Coupon := Box C) red o s c r
  have hu₂ : IsPath (s ++ r) (⟨[], .coupon (scalarBox δ), s ++ r⟩ ::
      (fullTurnWord (!o) s).map (Slice.whisker · [] r) : List (Sl C)) (s ++ r) :=
    ⟨by simp [Slice.src, Generator.src],
      by simpa [Slice.tgt, Generator.tgt] using (isPath_fullTurnWord (!o) s).whisker [] r⟩
  have read₂ : ∀ {s' r' : List (TangleEnd C)}, Recoloured red s s' → Recoloured red r r' →
      ReadsAs j α red (⟨[], .coupon (scalarBox δ), s ++ r⟩ ::
        (fullTurnWord (!o) s).map (Slice.whisker · [] r)) (s' ++ r')
        (⟨[], .coupon (scalarBox δ), s' ++ r'⟩ ::
          (fullTurnWord (!o) s').map (Slice.whisker · [] r')) (s' ++ r') := fun {s' r'} hs hr => by
    have n := nf_scalar (red := red) δ ([] : List (TangleEnd C)) (s ++ r)
    have n' := nf_scalar (red := red) δ ([] : List (TangleEnd C)) (s' ++ r')
    have h₁ := readsAs_of_no_red_cup (j := j) (α := α) (red := red)
      (W := [(⟨[], .coupon (scalarBox δ), s ++ r⟩ : Sl C)])
      (V := [(⟨[], .coupon (scalarBox δ), s' ++ r'⟩ : Sl C)]) (L := s' ++ r') (T := s' ++ r')
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (fun x hx _ => by
        simp [List.mem_singleton.1 hx, block, Generator.src, Generator.tgt, dualEnds])
      (fun x hx a => by simp [List.mem_singleton.1 hx, keep])
      (by rw [n, n']) (by rw [n, n']) (by rw [n, n'])
    exact h₁.append (readsAs_fullTurnWord (!o) hs r r' hr.length_eq)
  refine ⟨isUpper_nf hu₁ ha su₁ sa, isUpper_nf hu₂ ha su sa, fun L hL => ?_, fun L hL hf => ?_⟩
  all_goals
    obtain ⟨s', r', rfl, hs, hr⟩ := Recoloured.of_append hL
    have hgv : Valid g ((s' ++ r' ++ R).map Prod.snd) := by
      have := valid_evs (reads_nf ha sa).word
      simpa [hs.map_snd, hr.map_snd] using this
    have h₂ := read₂ hs hr
    have e₁ : evs (nf red ((kinkedCircleWord o s c o).map (Slice.whisker · [] r) ++ a)).word =
        .cup s.length true :: (tailEvs o s c r ++ g) := by
      rw [nf_append, n₁]
      simp only [Normal.below, evs_append, evs_map_whisker_right]
      rfl
    have e₁' : (nf red ((kinkedCircleWord o s c o).map (Slice.whisker · [] r) ++ a)).ends = R := by
      rw [nf_append, n₁]
      simp [Normal.below, R]
    have e₂ : evs (nf red ((⟨[], .coupon (scalarBox δ), s ++ r⟩ ::
        (fullTurnWord (!o) s).map (Slice.whisker · [] r)) ++ a)).word =
        evs (nf red (⟨[], .coupon (scalarBox δ), s ++ r⟩ ::
          (fullTurnWord (!o) s).map (Slice.whisker · [] r) : List (Sl C))).word ++ g := by
      rw [nf_append]
      simp only [Normal.below, evs_append, evs_map_whisker_right, g]
    have e₂' : (nf red ((⟨[], .coupon (scalarBox δ), s ++ r⟩ ::
        (fullTurnWord (!o) s).map (Slice.whisker · [] r)) ++ a)).ends =
        (nf red (⟨[], .coupon (scalarBox δ), s ++ r⟩ ::
          (fullTurnWord (!o) s).map (Slice.whisker · [] r) : List (Sl C))).ends ++ R := by
      rw [nf_append]
      rfl
  · rw [e₁, e₁', fit_kinkedCircle o hc hZ hs hr hgv]
    rw [e₂, e₂']
    exact (h₂.fit g R hgv).symm
  · rw [e₁, e₁', fit_kinkedCircle o hc hZ hs hr hgv] at hf
    obtain ⟨Φ, hΦU, hΦα⟩ := hΦ (lineObj s')
    rw [e₁, n₁]
    simp only [List.map_nil, pullW_nil]
    refine (zv_kinkedCircle j α hj o hc hZ hs hr hgv hf hΦU).trans ?_
    refine Eq.trans ?_ ((h₂.value g R hgv hf).symm.trans ?_)
    · have e := pullW_eq_of_evalEq (same_circleForm_point o s' hΦα) [] (r' ++ R)
        (L := s' ++ (r' ++ R)) (t := s' ++ (r' ++ R)) (t' := s' ++ (r' ++ R))
        (by simp [IsPath, pointS, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
          Generator.tgt])
        ⟨by simp [Slice.src, Slice.whisker, Generator.src],
          by simpa [Slice.tgt, Slice.whisker, Generator.tgt] using
            (isPath_fullTurnWord (!o) s').whisker [] (r' ++ R)⟩ (zv j α g)
      refine (eq_of_line_eq (List.append_assoc s' r' R) e).trans ?_
      simp [Function.comp_def, Slice.whisker]
    · rw [e₂]
      simp [Function.comp_def, Slice.whisker_whisker]

/-- **A kinked red circle is blown down.** The circle round a bundle gives its scalar times the
value with the opposite full turn of the bundle. -/
theorem value_kinkedCircle (hj : IsRightDualCoend F j) {I : ObjectProperty C}
    (hI : ModifiedTrace.IsIdeal I) (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    (o : Bool) {c : C} (hc : red c) {δ : k}
    (hΦ : ∀ A : C, ∃ Φ : A ⊗ F ⟶ A,
      (∀ U : C, A ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ≫ Φ =
        (α_ A U (Uᘁ : C)).inv ≫ circleBody o A U ▷ (Uᘁ : C) ≫ (α_ A U (Uᘁ : C)).hom ≫
          A ◁ pivotalEvaluation U ≫ (ρ_ A).hom) ∧
      A ◁ α ≫ Φ = δ • ((ρ_ A).hom ≫ kinkMap (!o) A))
    {s r : List (TangleEnd C)} {b a : List (Sl C)} (hb : IsPath [] b (s ++ r))
    (ha : IsPath (s ++ r) a []) (sb : IsSeparated red b) (sa : IsSeparated red a)
    {z : TangleEnd C} (hz : z ∈ (nf red b).ends ++ (nf red a).ends) (hzI : I z.1) :
    value j α red (fun P f => t P f)
        (b ++ ((kinkedCircleWord o s c o).map (Slice.whisker · [] r) ++ a)) =
      δ * value j α red (fun P f => t P f)
        (b ++ ((fullTurnWord (!o) s).map (Slice.whisker · [] r) ++ a)) := by
  have hZ : ¬ red z.1 := by
    rcases List.mem_append.1 hz with h | h
    exacts [(reads_nf hb sb).blue z h, (reads_nf ha sa).blue z h]
  have st : IsSeparated red ((fullTurnWord (Coupon := Box C) (!o) s).map
      (Slice.whisker · [] r)) := fun x hx hk => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [← map_liftNoCoupon_fullTurnWord] at hy
    exact isSeparated_map_liftNoCoupon red _ y hy hk
  have su : IsSeparated red (⟨[], .coupon (scalarBox δ), s ++ r⟩ ::
      (fullTurnWord (!o) s).map (Slice.whisker · [] r) : List (Sl C)) := fun x hx hk => by
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [block, Generator.src, Generator.tgt, dualEnds]
    · exact st x hx hk
  have hrel := related_kinkedCircle hj o hc hZ ha sa hΦ su
  have hu₂ : IsPath (s ++ r) (⟨[], .coupon (scalarBox δ), s ++ r⟩ ::
      (fullTurnWord (!o) s).map (Slice.whisker · [] r) : List (Sl C)) (s ++ r) :=
    ⟨by simp [Slice.src, Generator.src],
      by simpa [Slice.tgt, Generator.tgt] using (isPath_fullTurnWord (!o) s).whisker [] r⟩
  have e := value_eq_of_related hj hI ht hb (isPath_kinkedCircleWord o s c r) hu₂ ha sb
    (isSeparated_kinkedCircleWord red o s c r) su sa hrel hz hzI
  refine e.trans ?_
  have ht' : IsPath (s ++ r) ((fullTurnWord (Coupon := Box C) (!o) s).map (Slice.whisker · [] r))
      (s ++ r) := by
    simpa using (isPath_fullTurnWord (Coupon := Box C) (!o) s).whisker [] r
  exact value_scalar δ t (l := []) (r := s ++ r) hb (ht'.append ha) sb
    (isSeparated_append.2 ⟨st, sa⟩)

end Scalar

end Lyubashenko.Bichrome
