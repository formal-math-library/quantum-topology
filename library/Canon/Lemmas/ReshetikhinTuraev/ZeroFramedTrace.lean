/-
The invariant of a coloured closed braid with all framings zero.
-/
import Canon.Lemmas.ReshetikhinTuraev.FramedClosure
import Canon.Lemmas.ReshetikhinTuraev.LeafTrace
import Canon.Lemmas.ReshetikhinTuraev.TrivialStrand

/-!
# Coloured closed braids with framings zero

The trace of a labelled braid, divided by the twists of the colours to the powers of the writhes of
the components, is the invariant of the coloured closed braid with all framings zero.  It is the
same for isotopic closed braids, and a new last strand that goes once around the strand before it
multiplies it by the value of the Hopf link over the dimension of the colour of that strand.

## Main definitions

* `ReshetikhinTuraev.zeroFramedTrace k θ V w lab col`: this invariant.

## Main results

* `ReshetikhinTuraev.zeroFramedTrace_of_isotopicB`: isotopic closed braids.
* `ReshetikhinTuraev.zeroFramedTrace_twisted`: one more meridian.
* `ReshetikhinTuraev.endScalar_colouredTrace_eq`: other framings.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Limits TensorCat

noncomputable section

universe w v u

namespace Braid

variable {ι κ : Type*} {n : ℕ}

/-- Relabelling the slots. -/
theorem weightedExponent_comp (φ : κ → κ → ℤ) (g : ι → κ) (w : List (Fin (n - 1) × Bool))
    (lab : Fin n → ι) :
    weightedExponent φ w (g ∘ lab) = weightedExponent (fun x y => φ (g x) (g y)) w lab := by
  induction w generalizing lab with
  | nil => rfl
  | cons l w ih =>
    rw [weightedExponent_cons, weightedExponent_cons]
    exact congrArg _ (ih (lab ∘ BraidGroup.adjSwap n l.1))

/-- The weighted exponent sum for the weight zero. -/
theorem weightedExponent_zero (w : List (Fin (n - 1) × Bool)) (lab : Fin n → ι) :
    weightedExponent (fun _ _ => 0) w lab = 0 := by
  induction w generalizing lab with
  | nil => rfl
  | cons l w ih => rw [weightedExponent_cons, ih]; simp

/-- A new last strand that goes once around the strand before it adds two crossings of their
labels. -/
theorem weightedExponent_twisted (φ : ι → ι → ℤ) (w : List (Fin (n + 1 - 1) × Bool))
    (i : Fin (n + 1 + 1 - 1)) (hi : i.val = n) {lab : Fin (n + 1) → ι}
    (hlab : ∀ a, lab (strandPerm w a) = lab a) {lab' : Fin (n + 1 + 1) → ι}
    (h' : ∀ a : Fin (n + 1), lab' a.castSucc = lab a) :
    weightedExponent φ (MeridianStrand.twisted w i true) lab' = weightedExponent φ w lab +
      (φ (lab (Fin.last n)) (lab' (Fin.last (n + 1))) +
        φ (lab' (Fin.last (n + 1))) (lab (Fin.last n))) := by
  have hlift : ∀ x, lab' (strandPerm (w.map liftLetter) x) = lab' x := fun x => by
    induction x using Fin.lastCases with
    | last => rw [strandPerm_map_liftLetter_last]
    | cast x => rw [strandPerm_map_liftLetter_castSucc, h', h', hlab]
  have h1 : weightedExponent φ (w.map liftLetter) lab' = weightedExponent φ w lab :=
    weightedExponent_map_castSucc φ w lab lab' h'
  have e0 : lab' ⟨i.val, by omega⟩ = lab (Fin.last n) :=
    (congrArg lab' (Fin.ext hi)).trans (h' (Fin.last n))
  have e1 : lab' ⟨i.val + 1, by omega⟩ = lab' (Fin.last (n + 1)) :=
    congrArg lab' (Fin.ext (by simp [hi]))
  rw [MeridianStrand.twisted, weightedExponent_append, labelling_comp_inv hlift, h1,
    weightedExponent_cons, weightedExponent_cons, weightedExponent_nil]
  simp only [Function.comp_apply, adjSwap_mk_left, adjSwap_mk_right, if_true, e0, e1, add_zero]

end Braid

namespace ReshetikhinTuraev

open Braid

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {J : Type*} (V : J → C) [HasBiproduct V]

/-- The invariant of the closure of the word `w` with all framings zero, the slot `a` lying on the
component `lab a` with the colour `col (lab a)`. -/
def zeroFramedTrace {m n : ℕ} (w : List (Fin (n - 1) × Bool)) (lab : Fin n → Fin m)
    (col : Fin m → J) : k :=
  endScalar k (labelledTrace θ (fun c => biproduct.π V (col c) ≫ biproduct.ι V (col c))
    (fun c => twistScalar k θ (V (col c))) ⟨n, w, lab⟩)

variable {k θ}

/-- The trivial braid on one strand has the dimension of its colour as value. -/
theorem zeroFramedTrace_nil (hθ : IsTwist θ) (lab : Fin (0 + 1) → Fin 1) (col : Fin 1 → J) :
    zeroFramedTrace k θ V ([] : List (Fin (0 + 1 - 1) × Bool)) lab col =
      ribbonScalarDim k θ (V (col 0)) := by
  have h : slotTrace θ ([] : List (Fin (0 + 1 - 1) × Bool))
      ((fun c => biproduct.π V (col c) ≫ biproduct.ι V (col c)) ∘ lab) =
      ribbonDim θ (V (col 0)) := by
    refine Eq.trans ?_ (colouredTrace_trivialStrand θ V hθ fun _ => col 0)
    refine congrArg (slotTrace θ _) (funext fun a => ?_)
    rw [Function.comp_apply, Subsingleton.elim (lab a) 0]
  refine congrArg (endScalar k) (Eq.trans ?_ h)
  refine (congrArg (· • _) (Finset.prod_eq_one fun c _ => ?_)).trans (one_smul k _)
  exact (congrArg (_ ^ ·) neg_zero).trans (zpow_zero _)

/-- Renaming the components does not change the invariant with framings zero. -/
theorem zeroFramedTrace_comp_equiv {n m : ℕ} (w : List (Fin (n - 1) × Bool)) (lab : Fin n → Fin m)
    (σ : Equiv.Perm (Fin m)) (col : Fin m → J) :
    zeroFramedTrace k θ V w (σ.symm ∘ lab) (col ∘ σ) = zeroFramedTrace k θ V w lab col := by
  have hw : ∀ c, weightedExponent (fun x y => if x = c ∧ y = c then 1 else 0) w (σ.symm ∘ lab) =
      weightedExponent (fun x y => if x = σ c ∧ y = σ c then 1 else 0) w lab := fun c => by
    rw [weightedExponent_comp]
    simp only [Equiv.symm_apply_eq]
  simp only [zeroFramedTrace, labelledTrace, hw, Function.comp_apply]
  rw [Equiv.prod_comp σ fun c => twistScalar k θ (V (col c)) ^
    (-weightedExponent (fun x y => if x = c ∧ y = c then 1 else 0) w lab)]
  refine congrArg (endScalar k) (congrArg (_ • slotTrace θ w ·) (funext fun a => ?_))
  exact congrArg (fun c => biproduct.π V (col c) ≫ biproduct.ι V (col c)) (σ.apply_symm_apply _)

/-- The invariant of a framed closure is the one with framings zero times the twists of the colours
to the powers of the framings. -/
theorem endScalar_colouredTrace_eq (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ j, Function.Bijective (algebraMap k (End (V j)))) {n m : ℕ}
    {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} (h : IsFramedClosure w L e) (col : Fin m → J) :
    endScalar k (braidClosureValue.colouredTrace θ V w (col ∘ h.equiv.symm)) =
      (∏ c, twistScalar k θ (V (col c)) ^ L.framing c) * zeroFramedTrace k θ V w h.label col := by
  have ht : ∀ c, twistScalar k θ (V (col c)) ≠ 0 := fun c => twistScalar_ne_zero k θ (hV _)
  rw [zeroFramedTrace, labelledTrace, endScalar_smul h1, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun c _ => ?_, one_mul]
  · rfl
  · rw [h.weightedExponent_label, ← zpow_add₀ (ht c), add_neg_cancel, zpow_zero]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Closed braids that are isotopic have the same invariant with framings zero. -/
theorem zeroFramedTrace_of_isotopicB (hθ : IsRibbon θ)
    (hV : ∀ j, Function.Bijective (algebraMap k (End (V j)))) {n n' m : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)} {f : Fin m → Fin n}
    {f' : Fin m → Fin n'} {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f K) (h' : IsClosedBraidFrom w' f' K') (hK : K.IsotopicB K')
    {lab : Fin n → Fin m} {lab' : Fin n' → Fin m} (hlab : ∀ a, lab (strandPerm w a) = lab a)
    (hf : ∀ c, lab (f c) = c) (hlab' : ∀ a, lab' (strandPerm w' a) = lab' a)
    (hf' : ∀ c, lab' (f' c) = c) (col : Fin m → J) :
    zeroFramedTrace k θ V w lab col = zeroFramedTrace k θ V w' lab' col := by
  have hte : ∀ j, θ.hom.app (⨁ V) ≫ biproduct.π V j ≫ biproduct.ι V j =
      twistScalar k θ (V j) • biproduct.π V j ≫ biproduct.ι V j := fun j => by
    have hn : biproduct.π V j ≫ θ.hom.app (V j) = θ.hom.app (⨁ V) ≫ biproduct.π V j :=
      θ.hom.naturality (biproduct.π V j)
    rw [← Category.assoc, ← hn, ← twistScalar_smul_id k θ (hV j), Linear.comp_smul,
      Category.comp_id, Linear.smul_comp]
  exact congrArg (endScalar k) (labelledTrace_eq_of_lMarkovEquiv (k := k) hθ
    (fun c => twistScalar_ne_zero k θ (hV _)) (fun c => by simp) (fun c => hte _) w w' lab lab' hlab
    (lMarkovEquiv_of_isotopic_closedBraids h h' hK hlab hf hlab' hf'))

/-- **One more meridian.**  A last strand that goes once around the strand before it multiplies the
invariant with framings zero by the value of the Hopf link over the dimension of the colour of that
strand. -/
theorem zeroFramedTrace_twisted (hθ : IsTwist θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ j, Function.Bijective (algebraMap k (End (V j)))) {n m : ℕ}
    (w : List (Fin (n + 1 - 1) × Bool)) (i : Fin (n + 1 + 1 - 1)) (hi : i.val = n)
    {lab : Fin (n + 1) → Fin m} (hlab : ∀ a, lab (strandPerm w a) = lab a) (col : Fin (m + 1) → J)
    (ha : ribbonScalarDim k θ (V (col (lab (Fin.last n)).castSucc)) ≠ 0) :
    zeroFramedTrace k θ V (MeridianStrand.twisted w i true)
        (Fin.snoc (α := fun _ => Fin (m + 1)) (fun a => (lab a).castSucc) (Fin.last m)) col =
      endScalar k (sPairing θ (V (col (lab (Fin.last n)).castSucc)) (V (col (Fin.last m)))) /
        ribbonScalarDim k θ (V (col (lab (Fin.last n)).castSucc)) *
        zeroFramedTrace k θ V w lab fun c => col c.castSucc := by
  set lab' : Fin (n + 1 + 1) → Fin (m + 1) :=
    Fin.snoc (α := fun _ => Fin (m + 1)) (fun a => (lab a).castSucc) (Fin.last m)
  have hc : ∀ a : Fin (n + 1), lab' a.castSucc = (lab a).castSucc := fun a =>
    Fin.snoc_castSucc (α := fun _ => Fin (m + 1)) _ _ a
  have hl : lab' (Fin.last (n + 1)) = Fin.last m := Fin.snoc_last (α := fun _ => Fin (m + 1)) _ _
  have hw : ∀ φ : Fin (m + 1) → Fin (m + 1) → ℤ,
      weightedExponent φ (MeridianStrand.twisted w i true) lab' =
        weightedExponent (fun x y => φ x.castSucc y.castSucc) w lab +
          (φ (lab (Fin.last n)).castSucc (Fin.last m) +
            φ (Fin.last m) (lab (Fin.last n)).castSucc) := fun φ => by
    rw [weightedExponent_twisted φ w i hi (lab := fun a => (lab a).castSucc)
      (fun a => congrArg Fin.castSucc (hlab a)) hc, hl]
    exact congrArg (· + _) (weightedExponent_comp φ Fin.castSucc w lab)
  have hne : ∀ x : Fin m, x.castSucc ≠ Fin.last m := fun x => (Fin.castSucc_lt_last x).ne
  have hself : ∀ c : Fin m, weightedExponent (fun x y => if x = c.castSucc ∧ y = c.castSucc then 1
      else 0) (MeridianStrand.twisted w i true) lab' =
        weightedExponent (fun x y => if x = c ∧ y = c then 1 else 0) w lab := fun c => by
    rw [hw]
    simp [(hne c).symm]
  have hlast : weightedExponent (fun x y => if x = Fin.last m ∧ y = Fin.last m then 1
      else 0) (MeridianStrand.twisted w i true) lab' = 0 := by
    rw [hw]
    simp [hne, weightedExponent_zero]
  have hs : slotTrace θ (MeridianStrand.twisted w i true)
      ((fun c => biproduct.π V (col c) ≫ biproduct.ι V (col c)) ∘ lab') =
      (endScalar k (sPairing θ (V (col (lab (Fin.last n)).castSucc)) (V (col (Fin.last m)))) /
        ribbonScalarDim k θ (V (col (lab (Fin.last n)).castSucc))) •
        slotTrace θ w ((fun c : Fin m => biproduct.π V (col c.castSucc) ≫
          biproduct.ι V (col c.castSucc)) ∘ lab) := by
    rw [← slotTrace_twisted V hθ h1 (hV _) ha (col (Fin.last m)) w hi rfl]
    refine congrArg _ (funext fun a => ?_)
    induction a using Fin.lastCases with
    | last => rw [Fin.snoc_last, Function.comp_apply, hl]
    | cast a => rw [Fin.snoc_castSucc, Function.comp_apply, hc]; rfl
  simp only [zeroFramedTrace, labelledTrace, Fin.prod_univ_castSucc, hself, hlast, neg_zero,
    zpow_zero, mul_one]
  rw [hs, smul_comm, endScalar_smul h1]

end ReshetikhinTuraev

end
