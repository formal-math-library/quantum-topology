/-
Curls multiply the value of a word by powers of the twist of the colour.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.WordEq
import Canon.Lemmas.Kontsevich.Combinatorial.TwistedSlabs
import Canon.Lemmas.Tangle.MarkSum
import Canon.Lemmas.Tangle.Ribbon.Eval
import Canon.Lemmas.Tangle.Ribbon.TwistBlock
import Canon.Lemmas.Tangle.WordExamples
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Words up to curls

Closed words of slabs that agree in the presented ribbon category after insertion and deletion
of curls have, in a linear ribbon category and for a colour with a scalar twist `κ`, values that
differ by the power of `κ` of the number of these curls.

* `QuiverSeries.CurlEq`: agreement up to a number of curls.
* `QuiverSeries.CurlEq.eval_eq`: the values.
* `QuiverSeries.curlEq_of_isWordIn`: a word read with marks and the word without.
* `QuiverSeries.exists_curlEq_twistedSlabs`: a word with curls at its extrema and the word.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat TangleB TangleB.RibbonCat
  Kontsevich.Plat

namespace QuiverSeries

/-- The closed words `W` and `W'` give one morphism of the presented ribbon category up to
insertion and deletion of curls, `W` having `n` curls more. -/
inductive CurlEq : List (Slab RibbonCat.sig) → List (Slab RibbonCat.sig) → ℤ → Prop
  | of_wordEq {W W' : List (Slab RibbonCat.sig)} : WordEq [] [] W W' → CurlEq W W' 0
  | curl (n : ℤ) (s : Bool) (L R : List Bool) {w₁ w₂ : List (Slab RibbonCat.sig)} :
      IsPath [] w₁ (L ++ s :: R) → IsPath (L ++ s :: R) w₂ [] →
        CurlEq (w₁ ++ (twistSlabs n s L R ++ w₂)) (w₁ ++ w₂) n
  | symm {W W' : List (Slab RibbonCat.sig)} {n : ℤ} : CurlEq W W' n → CurlEq W' W (-n)
  | trans {W U W' : List (Slab RibbonCat.sig)} {m n : ℤ} :
      CurlEq W U m → CurlEq U W' n → CurlEq W W' (m + n)

/-- Words that agree up to curls are closed. -/
theorem CurlEq.isPath {W W' : List (Slab RibbonCat.sig)} {n : ℤ} (h : CurlEq W W' n) :
    IsPath (S := RibbonCat.sig) [] W [] ∧ IsPath (S := RibbonCat.sig) [] W' [] := by
  induction h with
  | of_wordEq e => exact ⟨e.1, e.2.1⟩
  | curl n s L R h₁ h₂ =>
    exact ⟨h₁.append ((isPath_twistSlabs n s L R).append h₂), h₁.append h₂⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ⟨ih.1, ih'.2⟩

section Eval

variable {K : Type*} [Field K] {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] [Linear K C] [MonoidalLinear K C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (S : C)

omit [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- The powers of a twist that is a scalar are scalars. -/
theorem eval_map_twistAut_zpow {κ : K} (hκ : κ ≠ 0) (s : Bool)
    (h : θ.hom.app ((eval hθ S).obj (pt s)) = κ • 𝟙 _) (n : ℤ) :
    (eval hθ S).map (twistAut s ^ n).hom = (κ ^ n) • 𝟙 _ := by
  let F := (eval hθ S).mapAut (pt s)
  have h1 : (F (twistAut s)).hom = κ • 𝟙 _ := (eval_map_curlR hθ S s).trans h
  have hinv : (F (twistAut s))⁻¹.hom = κ⁻¹ • 𝟙 _ := by
    have e : (F (twistAut s)).hom ≫ (F (twistAut s))⁻¹.hom = 𝟙 _ := (F (twistAut s)).hom_inv_id
    rw [h1, Linear.smul_comp, Category.id_comp] at e
    rw [← e, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  show (F (twistAut s ^ n)).hom = _
  rw [map_zpow]
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, zpow_zero, one_smul]; rfl
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one₀ hκ]
    show (F (twistAut s)).hom ≫ (F (twistAut s) ^ (k : ℤ)).hom = _
    rw [h1, ih, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]
  | pred k ih =>
    rw [zpow_sub_one, zpow_sub_one₀ hκ]
    show (F (twistAut s))⁻¹.hom ≫ (F (twistAut s) ^ (-(k : ℤ))).hom = _
    rw [hinv, ih, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]

/-- A scalar on one strand is a scalar on the whole word of strands. -/
theorem eval_map_whiskered {κ : K} (A B : RibbonCat) {P : RibbonCat} (f : P ⟶ P)
    (h : (eval hθ S).map f = κ • 𝟙 _) : (eval hθ S).map (A ◁ (f ▷ B)) = κ • 𝟙 _ := by
  have hr : (eval hθ S).map (f ▷ B) = κ • 𝟙 _ := by
    rw [Functor.Monoidal.map_whiskerRight, h, MonoidalLinear.smul_whiskerRight,
      id_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Functor.Monoidal.δ_μ]
  rw [Functor.Monoidal.map_whiskerLeft, hr, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.δ_μ]

/-- **Words up to curls in a linear ribbon category.** If the twist of the colour is the scalar
`κ`, words that agree up to `n` curls have values that differ by `κ ^ n`. -/
theorem CurlEq.eval_eq {κ : K} (hκ : κ ≠ 0)
    (h : ∀ s, θ.hom.app ((eval hθ S).obj (pt s)) = κ • 𝟙 _)
    {W W' : List (Slab RibbonCat.sig)} {n : ℤ} (e : CurlEq W W' n) (g : IsPath [] W [])
    (g' : IsPath [] W' []) :
    (eval hθ S).map (ofWord W g) = κ ^ n • (eval hθ S).map (ofWord W' g') := by
  induction e with
  | of_wordEq e =>
    obtain ⟨_, _, e⟩ := e
    rw [zpow_zero, one_smul]
    exact congrArg _ e
  | @curl n s L R w₁ w₂ h₁ h₂ =>
    have ht := isPath_twistSlabs n s L R
    rw [show ofWord _ g = ofWord w₁ h₁ ≫ ofWord _ ht ≫ ofWord w₂ h₂ from
        (ofWord_append h₁ (ht.append h₂)).trans (congrArg _ (ofWord_append ht h₂)),
      show ofWord _ g' = ofWord w₁ h₁ ≫ ofWord w₂ h₂ from ofWord_append h₁ h₂,
      Functor.map_comp, Functor.map_comp, Functor.map_comp]
    have e : (eval hθ S).map (ofWord _ ht) = κ ^ n • 𝟙 _ :=
      (congrArg _ (ofWord_twistSlabs_eq n s L R ht)).trans
        (eval_map_whiskered hθ S _ _ _ (eval_map_twistAut_zpow hθ S hκ s (h s) n))
    rw [e, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  | symm _ ih => rw [ih g' g, smul_smul, ← zpow_add₀ hκ, neg_add_cancel, zpow_zero, one_smul]
  | trans a _ ih ih' =>
    rw [ih g a.isPath.2, ih' a.isPath.2 g', smul_smul, zpow_add₀ hκ]

end Eval

variable {c : ℕ}

/-- **Marks are curls.** A word read with different marks agrees, up to the sum of the
multiplicities of the marks, with the word of the diagram. -/
theorem curlEq_of_isWordIn {T : TangleB 0 c} :
    ∀ {M : List (Mark 0 c)} {W w : List (Slab RibbonCat.sig)}, M.Nodup →
      T.IsWordIn 0 T.width 0 T.height M W → T.IsMorseWord w →
        CurlEq W w (M.map Mark.mult).sum := by
  intro M
  induction M with
  | nil =>
    intro W w _ hW hw
    have hp : IsPath [] W [] := by
      have h := hW.isPath_botWord_topWord
      rwa [show T.botWord = [] from T.faceWord_of_no_arcs false,
        show T.topWord = [] from T.faceWord_of_no_arcs true] at h
    rw [show w = W from IsWordIn.unique hw hW]
    exact .of_wordEq (.refl hp)
  | cons m M ih =>
    intro W w hM hW hw
    rw [List.nodup_cons] at hM
    have hz : m.height T ∈ Set.Icc 0 T.height := by
      show (T.comp m.comp m.param).2.2 ∈ _
      rcases m.comp with i | j
      · exact i.elim0
      · exact Set.Ioo_subset_Icc_self (T.circle_snd_snd_mem_Ioo j _)
    obtain ⟨w₁, w₂, ws, rfl, h₁, h₂, hmark, ⟨h0, h1⟩, -⟩ :=
      hW.exists_of_cons hM.1 hz
    obtain ⟨-, -, -, -, -, -, -, L, R, -, -, rfl⟩ := hmark
    have hp : IsPath [] (w₁ ++ (twistSlabs m.mult
        (decide ((deriv (T.comp m.comp) m.param).2.2 < 0)) L R ++ w₂)) [] := by
      have h := hW.isPath_botWord_topWord
      rwa [show T.botWord = [] from T.faceWord_of_no_arcs false,
        show T.topWord = [] from T.faceWord_of_no_arcs true] at h
    have hrest := ih hM.2 (h₁.append h0.le h1.le h₂) hw
    rw [List.map_cons, List.sum_cons]
    obtain ⟨Y, g₁, hY⟩ := isPath_append_iff.1 hp
    obtain ⟨Z, gt, g₂⟩ := isPath_append_iff.1 hY
    rcases eq_or_ne m.mult 0 with h | h
    · rw [h, zero_add, twistSlabs_zero, List.nil_append]
      exact hrest
    · obtain ⟨rfl, rfl⟩ := eq_of_isPath_twistSlabs h gt
      exact .trans (.curl _ _ _ _ g₁ g₂) hrest

/-- **Curls at the extrema.** A closed word with curls at its extrema agrees with the word up to
some number of curls. -/
theorem exists_curlEq_twistedSlabs (N : ℕ → ℤ) {w : List (Slab RibbonCat.sig)}
    (h : IsPath (S := RibbonCat.sig) [] w []) : ∃ n : ℤ, CurlEq (twistedSlabs N w) w n := by
  suffices key : ∀ (u w : List (Slab RibbonCat.sig)) {X : List Bool}, IsPath [] u X →
      IsPath X w [] → ∃ n : ℤ, CurlEq (u ++ twistedSlabs N w) (u ++ w) n by
    simpa using key [] w (X := []) rfl h
  intro u w
  induction w generalizing u with
  | nil =>
    intro X hu hw
    obtain rfl : X = [] := hw
    exact ⟨0, .of_wordEq (.refl (by simpa [twistedSlabs] using hu))⟩
  | cons s w ih =>
    intro X hu hw
    obtain ⟨rfl, hw⟩ := hw
    obtain ⟨n, hn⟩ := ih (u ++ [s]) (hu.append (show IsPath s.src [s] s.tgt from ⟨rfl, rfl⟩)) hw
    have htw : IsPath s.tgt (twistedSlabs N w) [] := isPath_twistedSlabs N hw
    simp only [List.append_assoc, List.singleton_append] at hn
    obtain ⟨L, g, R⟩ := s
    cases g with
    | box g => exact ⟨n, by simpa [twistedSlabs, twistedSlab] using hn⟩
    | cap b =>
      refine ⟨(if b then N (numCaps w) else N (numCaps w) - 1) + n, ?_⟩
      have hu' : IsPath [] u (L ++ (!b) :: b :: R) := by
        simpa [Slab.src, Gen.dom] using hu
      have h₂ : IsPath (S := RibbonCat.sig) (L ++ (!b) :: b :: R)
          (⟨L, .cap b, R⟩ :: twistedSlabs N w) [] := ⟨by simp [Slab.src, Gen.dom], htw⟩
      have e := CurlEq.curl (if b then N (numCaps w) else N (numCaps w) - 1) (!b) L (b :: R) hu' h₂
      simpa [twistedSlabs, twistedSlab, List.append_assoc] using e.trans hn
    | cup b =>
      refine ⟨(if b then -1 else 0) + n, ?_⟩
      have hu' : IsPath [] (u ++ [⟨L, .cup b, R⟩]) (L ++ b :: (!b) :: R) :=
        hu.append ⟨by simp [Slab.src, Gen.dom], by simp [IsPath, Slab.tgt, Gen.cod]⟩
      have h₂ : IsPath (S := RibbonCat.sig) (L ++ b :: (!b) :: R) (twistedSlabs N w) [] := by
        simpa [Slab.tgt, Gen.cod] using htw
      have e := CurlEq.curl (if b then (-1 : ℤ) else 0) b L ((!b) :: R) hu' h₂
      simp only [List.append_assoc, List.singleton_append] at e
      simpa [twistedSlabs, twistedSlab, List.append_assoc] using e.trans hn

end QuiverSeries
