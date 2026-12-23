/-
The value of a turned cable with a morphism from the unit put in, in a ribbon category.
-/
import Canon.Lemmas.Tangle.Coloured.ValueSlab
import Canon.Lemmas.Tangle.Coloured.GraphBraidColours
import Canon.Lemmas.Tangle.Ribbon.CableTurns
import Canon.Lemmas.Tangle.Ribbon.Functor

/-!
# A morphism from the unit absorbs the turns of a cable

Let `C` be a ribbon category. A class `t` of framed tangles on a block of strands, between
vertical strands, below any class `g`: if `t` admits only equal colours on its two lines and its
value is absorbed by every morphism from the unit object, then a morphism from the unit put in
at the block absorbs `t`
(`TangleB.FramedHom.insertMap_comp_cval_comp_tensor_of_absorbs`).

The class of a cable turned `k` times, the `k`-th power of the twist of the word of the cable,
is such a class: it admits only equal colours, its value is the `k`-th power of the ribbon
structure at the product of the colours, and a morphism from the unit object absorbs it
(`TangleB.FramedHom.insertMap_comp_cval_comp_twistWordAut_zpow`).
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open scoped ContDiff
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace CategoryTheory

/-- The component at an object of a power of a natural automorphism of the identity functor is
the power of its component. -/
theorem Aut.zpow_hom_app {D : Type*} [Category D] (φ : Aut (𝟭 D)) (k : ℤ) (X : D) :
    (φ ^ k).hom.app X = ((((evaluation D D).obj X).mapAut (𝟭 D) φ) ^ k).hom :=
  congrArg Iso.hom (map_zpow (((evaluation D D).obj X).mapAut (𝟭 D)) φ k)

namespace Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The automorphism of the identity functor of the additive envelope induced by an automorphism
of the identity functor, as a morphism of groups. -/
noncomputable def twistAutHom : Aut (𝟭 C) →* Aut (𝟭 (Mat_ C)) where
  toFun θ := twist θ
  map_one' := Iso.ext (NatTrans.ext (funext fun M => (id_eq_mono M).symm))
  map_mul' θ θ' := Iso.ext (NatTrans.ext (funext fun M => by
    change mono (M := M) (N := M) id (fun i => θ'.hom.app (M.X i) ≫ θ.hom.app (M.X i)) =
      mono (M := M) (N := M) id (fun i => θ'.hom.app (M.X i)) ≫
        mono (M := M) (N := M) id (fun i => θ.hom.app (M.X i))
    rw [mono_comp_mono]
    rfl))

/-- The diagonal entries of the component of a power of the induced automorphism are the
components of the power. -/
theorem twistAutHom_zpow_hom_app_apply_self (φ : Aut (𝟭 C)) (k : ℤ) (M : Mat_ C) (i : M.ι) :
    (twistAutHom φ ^ k).hom.app M i i = (φ ^ k).hom.app (M.X i) := by
  rw [← map_zpow]
  exact mono_apply_self (M := M) (N := M) id (fun j => (φ ^ k).hom.app (M.X j)) i

end Mat_

end CategoryTheory

namespace TangleB

namespace RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (U : Mat_ C)

/-- The matrix of a power of the twist of a word is the component of the power of the
automorphism of the identity functor of the additive envelope induced by the ribbon
structure. -/
theorem evalMat_twistWordAut_zpow (w : List Bool) (k : ℤ) :
    evalMat hθ U ((twistWordAut w ^ k).hom : ofList w ⟶ ofList w) =
      (Mat_.twistAutHom θ ^ k).hom.app (listObj (valuationObj U) w) := by
  let F := eval (Mat_.isRibbon_twist hθ) U
  let _ : F.Braided :=
    { braided := braided_of_pt F (μ_comp_eval_map_X (Mat_.isRibbon_twist hθ) U) }
  have hpres : TensorCat.PreservesTwist F twist (Mat_.twist θ) :=
    preservesTwist_of_pt F (Mat_.isRibbon_twist hθ).1
      (eval_map_curlR (Mat_.isRibbon_twist hθ) U)
  have e1 : F.mapAut (ofList w) (twistWordAut w) =
      ((evaluation (Mat_ C) (Mat_ C)).obj (F.obj (ofList w))).mapAut (𝟭 (Mat_ C))
        (Mat_.twistAutHom θ) := Iso.ext (hpres (ofList w))
  have e2 : F.mapAut (ofList w) (twistWordAut w ^ k) =
      (((evaluation (Mat_ C) (Mat_ C)).obj (F.obj (ofList w))).mapAut (𝟭 (Mat_ C))
        (Mat_.twistAutHom θ)) ^ k := by
    rw [map_zpow, e1]
  exact (congrArg Iso.hom e2).trans (Aut.zpow_hom_app (Mat_.twistAutHom θ) k _).symm

end RibbonCat

namespace FramedHom

open RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- **A morphism from the unit absorbs a class on its block.** Let `t` be a class on a block of
strands that admits only equal colours on its two lines and whose value is absorbed by every
morphism from the unit object into the product of the colours of the block. Below any class
`g`, and between vertical strands, the value with `t` after a morphism from the unit put in at
the block is the value without `t`. -/
theorem insertMap_comp_cval_comp_tensor_of_absorbs {l w r z : List Bool} (t : FramedHom w w)
    (ht : ∀ α β : List C, t.Admits α β → α = β)
    (hq : ∀ Wc : List (C × Bool), Wc.map Prod.snd = w →
      t.Admits (Wc.map Prod.fst) (Wc.map Prod.fst) →
        ∀ q : 𝟙_ C ⟶ listObj signedObj Wc, q ≫ t.cval hθ Wc Wc = q)
    (g : FramedHom (l ++ (w ++ r)) z)
    (hc : (FramedHom.stacking.comp (FramedHom.stacking.tensor (strands l)
      (FramedHom.stacking.tensor t (strands r))) g).NoCircles)
    (Lc Wc Rc : List (C × Bool)) (hl : Lc.map Prod.snd = l) (hw : Wc.map Prod.snd = w)
    (hr : Rc.map Prod.snd = r) {vt : List (C × Bool)}
    (hA : (FramedHom.stacking.comp (FramedHom.stacking.tensor (strands l)
      (FramedHom.stacking.tensor t (strands r))) g).Admits
        ((Lc ++ (Wc ++ Rc)).map Prod.fst) (vt.map Prod.fst))
    (hz : vt.map Prod.snd = z) (q : 𝟙_ C ⟶ listObj signedObj Wc) :
    listWhiskerLeft signedObj Lc (insertMap signedObj q Rc) ≫
        (FramedHom.stacking.comp (FramedHom.stacking.tensor (strands l)
          (FramedHom.stacking.tensor t (strands r))) g).cval hθ (Lc ++ (Wc ++ Rc)) vt =
      listWhiskerLeft signedObj Lc (insertMap signedObj q Rc) ≫
        g.cval hθ (Lc ++ (Wc ++ Rc)) vt := by
  have : Nonempty C := ⟨𝟙_ C⟩
  subst hl hw hr
  obtain ⟨β, h₁, h₂⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 hA
  obtain ⟨α₁, α₂, β₁, β₂, e₁, rfl, hs₁, h₃⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h₁
  obtain ⟨α₃, α₄, β₃, β₄, rfl, rfl, h₄, hs₂⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h₃
  obtain ⟨rfl, hlen₁⟩ := (admits_strands_iff _).1 hs₁
  obtain ⟨rfl, hlen₄⟩ := (admits_strands_iff _).1 hs₂
  obtain rfl := ht _ _ h₄
  rw [List.map_append, List.map_append] at e₁
  obtain ⟨rfl, e₂⟩ := List.append_inj e₁ (by rw [hlen₁]; simp)
  obtain ⟨rfl, rfl⟩ := List.append_inj' e₂ (by rw [hlen₄]; simp)
  have hcσ := (FramedHom.stacking.noCircles_comp hc).1
  have hcτ := (FramedHom.stacking.noCircles_tensor hcσ).2
  have hmap : (Lc ++ (Wc ++ Rc)).map Prod.fst =
      Lc.map Prod.fst ++ (Wc.map Prod.fst ++ Rc.map Prod.fst) := by simp
  have h₁' : (FramedHom.stacking.tensor (strands (Lc.map Prod.snd))
      (FramedHom.stacking.tensor t (strands (Rc.map Prod.snd)))).Admits
        ((Lc ++ (Wc ++ Rc)).map Prod.fst) ((Lc ++ (Wc ++ Rc)).map Prod.fst) := by
    rw [hmap] at h₁ ⊢
    exact h₁
  have h₂' : g.Admits ((Lc ++ (Wc ++ Rc)).map Prod.fst) (vt.map Prod.fst) := by
    rw [hmap]
    exact h₂
  have h₃' : (FramedHom.stacking.tensor t (strands (Rc.map Prod.snd))).Admits
      ((Wc ++ Rc).map Prod.fst) ((Wc ++ Rc).map Prod.fst) := by
    rw [List.map_append]
    exact h₃
  rw [cval_comp hθ hc h₁' h₂' (by simp) (by simp) hz,
    cval_strands_tensor hθ Lc hcσ h₃' (by simp) (by simp),
    cval_tensor_strands hθ Rc hcτ h₄ rfl rfl, ← Category.assoc, ← listWhiskerLeft_comp]
  congr 2
  rw [insertMap, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← comp_whiskerRight_assoc, hq Wc rfl h₄ q]

/-! ### A cable turned `k` times -/

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] in
/-- A morphism from the unit object absorbs the powers of a twist. -/
theorem comp_zpow_hom_app_of_isTwist {φ : Aut (𝟭 C)} (h : TensorCat.IsTwist φ) (k : ℤ) {Y : C}
    (q : 𝟙_ C ⟶ Y) : q ≫ (φ ^ k).hom.app Y = q := by
  have h1 : ((evaluation C C).obj (𝟙_ C)).mapAut (𝟭 C) φ = 1 := Iso.ext h.app_unit
  have h2 : (φ ^ k).hom.app (𝟙_ C) = 𝟙 _ := by
    rw [Aut.zpow_hom_app, h1, one_zpow]
    rfl
  have hn := (φ ^ k).hom.naturality q
  rw [h2] at hn
  exact hn.trans (Category.id_comp _)

/-- Abscissas of the strands of a cable, and of its axis, in a box of width two. -/
theorem exists_isCableConfig (n : ℕ) : ∃ (W A : ℝ) (x : Fin n → ℝ), IsCableConfig W A x := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx : ∀ i : Fin n, 0 < (((i : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) ∧
      (((i : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) ≤ 1 := fun i =>
    ⟨by positivity, (div_le_one hn).2 (by
      have : ((i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.2.le
      linarith)⟩
  have habs : ∀ i : Fin n, |(((i : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) - 1| < 1 := fun i => by
    rw [abs_lt]
    constructor <;> linarith [(hx i).1, (hx i).2]
  refine ⟨2, 1, fun i => (((i : ℕ) : ℝ) + 1) / ((n : ℝ) + 1), by norm_num, ?_, habs, habs,
    fun i => by norm_num; simpa using habs i⟩
  intro i j hij
  have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
  exact div_lt_div_of_pos_right (by linarith) hn

/-- The class of a cable turned `k` times is the class of a braid of graphs whose strands end
over the points over which they begin. -/
theorem exists_isClassOf_real_twistWordAut_zpow {n : ℕ} (d : Fin n → Bool) (k : ℤ) :
    ∃ (W : ℝ) (P : Fin n → ℝ → ℝ × ℝ) (h : IsGraphBraid W 1 P) (ψ : Fin n → ℝ → ℝ)
      (hψ : IsGraphFraming 1 ψ), (∀ i, P i 1 = P i 0) ∧
        (FramedHom.stacking.real (twistWordAut (List.ofFn d) ^ k).hom :
          FramedHom (List.ofFn d) (List.ofFn d)).IsClassOf
            (FramedTangleB.graphBraid h hψ d) := by
  obtain ⟨W, A, x, hc⟩ := exists_isCableConfig n
  have hφ : ContDiff ℝ ∞ fun z : ℝ => (k : ℝ) * (2 * Real.pi) * z :=
    contDiff_const.mul contDiff_id
  have h0 : (fun z : ℝ => (k : ℝ) * (2 * Real.pi) * z) 0 = 0 := by simp
  have h1 : (fun z : ℝ => (k : ℝ) * (2 * Real.pi) * z) 1 = k * (2 * Real.pi) := by simp
  refine ⟨W, _, hc.isGraphBraid_of_phase one_pos hφ h0 h1, _,
    isGraphFraming_of_phase hφ h0 h1, fun i => ?_,
    FramedHom.stacking.isClassOf_twistWordAut_zpow_spin k hc hφ h0 h1 _ _ d⟩
  have e : (k : ℝ) * (2 * Real.pi) * 1 = (k : ℝ) * (2 * Real.pi) := mul_one _
  have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 :=
    Real.sin_eq_zero_iff.2 ⟨2 * k, by push_cast; ring⟩
  simp only [spinStrands, mul_zero, Real.cos_zero, Real.sin_zero, e,
    Real.cos_int_mul_two_pi, hs]

/-- The class of a cable turned `k` times has no closed component. -/
theorem noCircles_real_twistWordAut_zpow (w : List Bool) (k : ℤ) :
    (FramedHom.stacking.real (twistWordAut w ^ k).hom : FramedHom w w).NoCircles := by
  obtain ⟨n, d, rfl⟩ : ∃ (n : ℕ) (d : Fin n → Bool), w = List.ofFn d :=
    ⟨w.length, w.get, (List.ofFn_get w).symm⟩
  obtain ⟨W, P, h, ψ, hψ, -, hcl⟩ := exists_isClassOf_real_twistWordAut_zpow d k
  exact ⟨n, _, hcl⟩

/-- The class of a cable turned `k` times admits only equal colours on its two lines. -/
theorem eq_of_admits_real_twistWordAut_zpow {S : Type*} [Nonempty S] (w : List Bool) (k : ℤ)
    {α β : List S}
    (hA : (FramedHom.stacking.real (twistWordAut w ^ k).hom : FramedHom w w).Admits α β) :
    α = β := by
  obtain ⟨n, d, rfl⟩ : ∃ (n : ℕ) (d : Fin n → Bool), w = List.ofFn d :=
    ⟨w.length, w.get, (List.ofFn_get w).symm⟩
  obtain ⟨W, P, h, ψ, hψ, hP, hcl⟩ := exists_isClassOf_real_twistWordAut_zpow d k
  exact h.eq_of_admits_tangle d (fun i j hij => by rw [hP i, hP j]; exact hij)
    (hcl.admits_iff.1 hA)

/-- **The value of a cable turned `k` times** is the `k`-th power of the ribbon structure at the
product of the colours of the cable. -/
theorem cval_real_twistWordAut_zpow {φ : Aut (𝟭 C)} (hφ : TensorCat.IsRibbon φ) (k : ℤ)
    (Wc : List (C × Bool))
    (hadm : (FramedHom.stacking.real (twistWordAut (Wc.map Prod.snd) ^ k).hom :
      FramedHom (Wc.map Prod.snd) (Wc.map Prod.snd)).Admits (Wc.map Prod.fst)
        (Wc.map Prod.fst)) :
    (FramedHom.stacking.real (twistWordAut (Wc.map Prod.snd) ^ k).hom :
      FramedHom (Wc.map Prod.snd) (Wc.map Prod.snd)).cval hφ Wc Wc =
      (φ ^ k).hom.app (listObj signedObj Wc) := by
  have hn : Nonempty C := ⟨𝟙_ C⟩
  obtain ⟨s⟩ := nonempty_colourSystem (vb := Wc) (vt := Wc) hadm rfl rfl
  have _ := s.nonempty
  rw [cval_eq_entry hφ (noCircles_real_twistWordAut_zpow _ k) s]
  refine eq_of_heq ((s.entry_heq_evalMat hφ _ rfl).trans ?_)
  have hik : s.i = s.k :=
    memberColours_injective s.U _ (eq_of_admits_real_twistWordAut_zpow _ k s.admits)
  have key : HEq (evalMat hφ s.U ((twistWordAut (Wc.map Prod.snd) ^ k).hom :
        ofList (Wc.map Prod.snd) ⟶ ofList (Wc.map Prod.snd)) s.i s.k)
      (evalMat hφ s.U ((twistWordAut (Wc.map Prod.snd) ^ k).hom :
        ofList (Wc.map Prod.snd) ⟶ ofList (Wc.map Prod.snd)) s.i s.i) := by
    rw [← hik]
  have e : evalMat hφ s.U ((twistWordAut (Wc.map Prod.snd) ^ k).hom :
      ofList (Wc.map Prod.snd) ⟶ ofList (Wc.map Prod.snd)) s.i s.i =
      (φ ^ k).hom.app ((listObj (valuationObj s.U) (Wc.map Prod.snd)).X s.i) := by
    exact (congrFun (congrFun (evalMat_twistWordAut_zpow hφ s.U (Wc.map Prod.snd) k) s.i)
      s.i).trans (Mat_.twistAutHom_zpow_hom_app_apply_self φ k _ s.i)
  refine key.trans ((heq_of_eq e).trans ?_)
  exact congr_arg_heq (fun A : C => (φ ^ k).hom.app A)
    ((listObj_X_eq_listObj_memberWord s.U _ s.i).trans (congrArg (listObj signedObj) s.word_i))

/-- **A morphism from the unit absorbs the turns of a cable.** Below any class `g`, and between
vertical strands, the value with the cable on the block `w` turned `k` times, after a morphism
from the unit object put in at the block, is the value without the turns. -/
theorem insertMap_comp_cval_comp_twistWordAut_zpow (k : ℤ) {l w r z : List Bool}
    (g : FramedHom (l ++ (w ++ r)) z)
    (hc : (FramedHom.stacking.comp (FramedHom.stacking.tensor (strands l)
      (FramedHom.stacking.tensor
        (FramedHom.stacking.real (twistWordAut w ^ k).hom : FramedHom w w) (strands r)))
          g).NoCircles)
    (Lc Wc Rc : List (C × Bool)) (hl : Lc.map Prod.snd = l) (hw : Wc.map Prod.snd = w)
    (hr : Rc.map Prod.snd = r) {vt : List (C × Bool)}
    (hA : (FramedHom.stacking.comp (FramedHom.stacking.tensor (strands l)
      (FramedHom.stacking.tensor
        (FramedHom.stacking.real (twistWordAut w ^ k).hom : FramedHom w w) (strands r)))
          g).Admits ((Lc ++ (Wc ++ Rc)).map Prod.fst) (vt.map Prod.fst))
    (hz : vt.map Prod.snd = z) (q : 𝟙_ C ⟶ listObj signedObj Wc) :
    listWhiskerLeft signedObj Lc (insertMap signedObj q Rc) ≫
        (FramedHom.stacking.comp (FramedHom.stacking.tensor (strands l)
          (FramedHom.stacking.tensor
            (FramedHom.stacking.real (twistWordAut w ^ k).hom : FramedHom w w) (strands r)))
              g).cval hθ (Lc ++ (Wc ++ Rc)) vt =
      listWhiskerLeft signedObj Lc (insertMap signedObj q Rc) ≫
        g.cval hθ (Lc ++ (Wc ++ Rc)) vt := by
  have : Nonempty C := ⟨𝟙_ C⟩
  refine insertMap_comp_cval_comp_tensor_of_absorbs hθ _
    (fun α β h => eq_of_admits_real_twistWordAut_zpow w k h) (fun Wc' hw' hadm q' => ?_)
    g hc Lc Wc Rc hl hw hr hA hz q
  subst hw'
  rw [cval_real_twistWordAut_zpow (φ := θ) hθ k Wc' hadm]
  exact comp_zpow_hom_app_of_isTwist (φ := θ) hθ.1 k q'

end FramedHom

end TangleB
