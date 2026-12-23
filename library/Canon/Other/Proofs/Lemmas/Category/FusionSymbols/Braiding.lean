import Canon.Other.Proofs.Category.Fusion.VecG
import Canon.Other.Proofs.Category.FusionSymbols
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braidings from scalars on multiplicity-free fusion rules

Scalars `R x y z`, one for each summand `z` of `x ⊗ y`, that satisfy the hexagon equations with
the 6j-symbols give a braiding on the category that these define. The second hexagon is the first
one for the inverse scalars with the first two arguments exchanged.
-/

namespace Canon.FusionSymbols

open CategoryTheory MonoidalCategory GradedVect VecG

universe v u

variable {k : Type v} [CommRing k] {L : Type u} (S : FusionSymbols k L)

/-- The first hexagon equation for scalars on the fusion rules. -/
def Hexagon (R : L → L → L → kˣ) : Prop :=
  ∀ x y z w p q', p ∈ S.fusion x y → w ∈ S.fusion p z → q' ∈ S.fusion z x → w ∈ S.fusion y q' →
    ∑ q ∈ S.fusion y z, S.F x y z w p q * R x q w * S.F y z x w q q' =
      R x y p * S.F y x z w p q' * R x z q'

variable {S} (hcomm : ∀ x y, S.fusion x y = S.fusion y x)

/-- Exchanging the two factors of a product basis, keeping the summand. -/
def swapIndex (X Y : GradedVect k L) : (S.tensor X Y).Index ≃ (S.tensor Y X).Index where
  toFun a := ⟨a.1.swap, a.2.1, hcomm (X.degree a.1.1) (Y.degree a.1.2) ▸ a.2.2⟩
  invFun b := ⟨b.1.swap, b.2.1, hcomm (Y.degree b.1.1) (X.degree b.1.2) ▸ b.2.2⟩
  left_inv _ := tensor_index_ext.2 ⟨rfl, rfl, rfl⟩
  right_inv _ := tensor_index_ext.2 ⟨rfl, rfl, rfl⟩

theorem swapIndex_degree (X Y : GradedVect k L) (a : (S.tensor X Y).Index) :
    (S.tensor Y X).degree (swapIndex hcomm X Y a) = (S.tensor X Y).degree a :=
  rfl

/-- The braiding morphisms defined by scalars on the fusion rules. -/
noncomputable def braidIso (R : L → L → L → kˣ) (X Y : GradedVect k L) :
    S.tensor X Y ≅ S.tensor Y X :=
  monomialIso (swapIndex hcomm X Y) (swapIndex_degree hcomm X Y)
    fun a => R (X.degree a.1.1) (Y.degree a.1.2) a.2.1

variable (R : L → L → L → kˣ)

theorem matrix_braid {X Y : GradedVect k L} (a : (S.tensor X Y).Index)
    (b : (S.tensor Y X).Index) :
    matrix (braidIso hcomm R X Y).hom a b =
      open scoped Classical in
      if swapIndex hcomm X Y a = b then (R (X.degree a.1.1) (Y.degree a.1.2) a.2.1 : k) else 0 := by
  classical
  refine (matrix_monomial (swapIndex hcomm X Y) (swapIndex_degree hcomm X Y)
    (fun a => (R (X.degree a.1.1) (Y.degree a.1.2) a.2.1 : k)) a b).trans ?_
  congr

theorem matrix_braid_comp {X Y W : GradedVect k L} (f : S.tensor Y X ⟶ W)
    (a : (S.tensor X Y).Index) (u : W.Index) :
    matrix ((braidIso hcomm R X Y).hom ≫ f) a u =
      R (X.degree a.1.1) (Y.degree a.1.2) a.2.1 * matrix f (swapIndex hcomm X Y a) u :=
  monomial_comp_apply (swapIndex hcomm X Y) (swapIndex_degree hcomm X Y) _ f a u

theorem matrix_comp_braid {X Y W : GradedVect k L} (f : W ⟶ S.tensor X Y) (s : W.Index)
    (b : (S.tensor Y X).Index) :
    matrix (f ≫ (braidIso hcomm R X Y).hom) s b =
      matrix f s ((swapIndex hcomm X Y).symm b) *
        R (X.degree b.1.2) (Y.degree b.1.1) b.2.1 :=
  comp_monomial_apply f (swapIndex hcomm X Y) (swapIndex_degree hcomm X Y) _ s b

theorem braid_naturality {X X' Y Y' : GradedVect k L} (f : X ⟶ X') (g : Y ⟶ Y') :
    S.tensorMap f g ≫ (braidIso hcomm R X' Y').hom =
      (braidIso hcomm R X Y).hom ≫ S.tensorMap g f := by
  classical
  ext a b
  rw [matrix_comp_braid, matrix_braid_comp]
  show (if a.2.1 = b.2.1 then matrix f a.1.1 b.1.2 * matrix g a.1.2 b.1.1 else 0) *
      (R (X'.degree b.1.2) (Y'.degree b.1.1) b.2.1 : k) =
    R (X.degree a.1.1) (Y.degree a.1.2) a.2.1 *
      if a.2.1 = b.2.1 then matrix g a.1.2 b.1.1 * matrix f a.1.1 b.1.2 else 0
  by_cases hz : a.2.1 = b.2.1
  · rw [if_pos hz, if_pos hz]
    by_cases hf : matrix f a.1.1 b.1.2 = 0
    · simp [hf]
    by_cases hg : matrix g a.1.2 b.1.1 = 0
    · simp [hg]
    rw [show R (X'.degree b.1.2) (Y'.degree b.1.1) b.2.1 =
      R (X.degree a.1.1) (Y.degree a.1.2) a.2.1 from
      congr (congr (congrArg R (degree_eq_of_matrix_ne_zero f hf).symm)
        (degree_eq_of_matrix_ne_zero g hg).symm) hz.symm]
    ring
  · rw [if_neg hz, if_neg hz, zero_mul, mul_zero]

theorem matrix_braid_tensor_comp {X Y Z W : GradedVect k L}
    (f : S.tensor (S.tensor Y X) Z ⟶ W) (a : (S.tensor (S.tensor X Y) Z).Index) (u : W.Index) :
    matrix (S.tensorMap (braidIso hcomm R X Y).hom (𝟙 Z) ≫ f) a u =
      R (X.degree a.1.1.1.1) (Y.degree a.1.1.1.2) a.1.1.2.1 *
        matrix f ⟨(swapIndex hcomm X Y a.1.1, a.1.2), a.2.1, a.2.2⟩ u := by
  classical
  rw [matrix_comp, Matrix.mul_apply,
    Finset.sum_eq_single (⟨(swapIndex hcomm X Y a.1.1, a.1.2), a.2.1, a.2.2⟩ :
      (S.tensor (S.tensor Y X) Z).Index) ?_ (by simp)]
  · simp [tensorMap, matrix_braid, matrix_id_apply]
  · intro c _ hc
    simp only [tensorMap, matrix_homMk, matrix_braid, matrix_id_apply]
    split_ifs with h₁ h₂ h₃ <;> try simp only [mul_zero, zero_mul]
    exact (hc (tensor_index_ext.2 ⟨h₂.symm, h₃.symm, h₁.symm⟩)).elim

theorem matrix_comp_tensor_braid {X Y Z W : GradedVect k L}
    (f : W ⟶ S.tensor Y (S.tensor X Z)) (s : W.Index)
    (b : (S.tensor Y (S.tensor Z X)).Index) :
    matrix (f ≫ S.tensorMap (𝟙 Y) (braidIso hcomm R X Z).hom) s b =
      matrix f s ⟨(b.1.1, (swapIndex hcomm X Z).symm b.1.2), b.2.1, b.2.2⟩ *
        R (X.degree b.1.2.1.2) (Z.degree b.1.2.1.1) b.1.2.2.1 := by
  classical
  rw [matrix_comp, Matrix.mul_apply,
    Finset.sum_eq_single (⟨(b.1.1, (swapIndex hcomm X Z).symm b.1.2), b.2.1, b.2.2⟩ :
      (S.tensor Y (S.tensor X Z)).Index) ?_ (by simp)]
  · simp [tensorMap, matrix_braid, matrix_id_apply]
    rfl
  · intro c _ hc
    simp only [tensorMap, matrix_homMk, matrix_braid, matrix_id_apply]
    split_ifs with h₁ h₂ h₃ <;> try simp only [mul_zero, zero_mul]
    exact (hc (tensor_index_ext.2 ⟨h₂, (Equiv.eq_symm_apply _).2 h₃, h₁⟩)).elim

theorem braid_hexagon (hR : S.Hexagon R) (X Y Z : GradedVect k L) :
    S.associatorHom X Y Z ≫ (braidIso hcomm R X (S.tensor Y Z)).hom ≫ S.associatorHom Y Z X =
      S.tensorMap (braidIso hcomm R X Y).hom (𝟙 Z) ≫ S.associatorHom Y X Z ≫
        S.tensorMap (𝟙 Y) (braidIso hcomm R X Z).hom := by
  classical
  ext a b
  let x := X.degree a.1.1.1.1
  let y := Y.degree a.1.1.1.2
  let z := Z.degree a.1.2
  rw [matrix_braid_tensor_comp, matrix_comp_tensor_braid, matrix_comp, Matrix.mul_apply]
  simp only [matrix_braid_comp]
  let same : Prop := a.1.1.1.1 = b.1.2.1.2 ∧ a.1.1.1.2 = b.1.1 ∧ a.1.2 = b.1.2.1.1 ∧
    a.2.1 = b.2.1
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    ((S.sum_right_collapse a.1.1.1.1 a.1.1.1.2 a.1.2 a.2.1
      (fun q => if same then
        S.F x y z a.2.1 a.1.1.2.1 q * R x q a.2.1 * S.F y z x a.2.1 q b.1.2.2.1 else 0)
      fun q hq => by
        rw [S.F_eq_zero _ _ _ _ _ _ (fun e => hq e.2.2.2), zero_mul, zero_mul, ite_self]).trans ?_)
  · show (if a.1.1.1.1 = j.1.1 ∧ a.1.1.1.2 = j.1.2.1.1 ∧ a.1.2 = j.1.2.1.2 ∧ a.2.1 = j.2.1 then
        S.F x y z a.2.1 a.1.1.2.1 j.1.2.2.1 else 0) *
      ((R (X.degree j.1.1) j.1.2.2.1 j.2.1 : k) *
        if j.1.2.1.1 = b.1.1 ∧ j.1.2.1.2 = b.1.2.1.1 ∧ j.1.1 = b.1.2.1.2 ∧ j.2.1 = b.2.1 then
          S.F (Y.degree j.1.2.1.1) (Z.degree j.1.2.1.2) (X.degree j.1.1) j.2.1 j.1.2.2.1
            b.1.2.2.1
        else 0) = _
    by_cases h : a.1.1.1.1 = j.1.1 ∧ a.1.1.1.2 = j.1.2.1.1 ∧ a.1.2 = j.1.2.1.2 ∧ a.2.1 = j.2.1
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      by_cases hs : same
      · obtain ⟨e₁, e₂, e₃, e₄⟩ := hs
        have he : j.1.2.1.1 = b.1.1 ∧ j.1.2.1.2 = b.1.2.1.1 ∧ j.1.1 = b.1.2.1.2 ∧ j.2.1 = b.2.1 :=
          ⟨h₂.symm.trans e₂, h₃.symm.trans e₃, h₁.symm.trans e₁, h₄.symm.trans e₄⟩
        simp only [if_pos (And.intro h₁ (And.intro h₂ (And.intro h₃ h₄))), if_pos he,
          if_pos (show same from ⟨e₁, e₂, e₃, e₄⟩)]
        simp only [x, y, z, h₁, h₂, h₃, h₄]
        ring
      · have he : ¬(j.1.2.1.1 = b.1.1 ∧ j.1.2.1.2 = b.1.2.1.1 ∧ j.1.1 = b.1.2.1.2 ∧
          j.2.1 = b.2.1) :=
          fun e => hs ⟨h₁.trans e.2.2.1, h₂.trans e.1, h₃.trans e.2.1, h₄.trans e.2.2.2⟩
        simp only [if_pos (And.intro h₁ (And.intro h₂ (And.intro h₃ h₄))), if_neg he, if_neg hs,
          mul_zero]
    · rw [if_neg h, if_neg h, zero_mul]
  · show _ = (R x y a.1.1.2.1 : k) *
      ((if a.1.1.1.2 = b.1.1 ∧ a.1.1.1.1 = b.1.2.1.2 ∧ a.1.2 = b.1.2.1.1 ∧ a.2.1 = b.2.1 then
        S.F y x z a.2.1 a.1.1.2.1 b.1.2.2.1 else 0) *
        R (X.degree b.1.2.1.2) (Z.degree b.1.2.1.1) b.1.2.2.1)
    by_cases hs : same
    · obtain ⟨e₁, e₂, e₃, e₄⟩ := hs
      simp only [same, e₁, e₂, e₃, e₄, and_self, if_true, x, y, z]
      rw [hR _ _ _ _ _ _ (by simpa only [e₁, e₂] using a.1.1.2.2)
        (by simpa only [e₃, e₄] using a.2.2) b.1.2.2.2 b.2.2, mul_assoc]
    · simp only [if_neg hs, Finset.sum_const_zero]
      rw [if_neg fun e => hs ⟨e.2.1, e.1, e.2.2.1, e.2.2.2⟩, zero_mul, mul_zero]

theorem braid_inv (X Y : GradedVect k L) :
    (braidIso hcomm (fun x y z => (R y x z)⁻¹) X Y).inv = (braidIso hcomm R Y X).hom := by
  refine Iso.inv_ext ?_
  classical
  ext a b
  rw [matrix_braid_comp, matrix_braid, matrix_id_apply]
  have : swapIndex hcomm Y X (swapIndex hcomm X Y a) = a :=
    tensor_index_ext.2 ⟨rfl, rfl, rfl⟩
  rw [this]
  split_ifs with e
  · exact Units.inv_mul _
  · exact mul_zero _

/-- The braided category defined by scalars satisfying both hexagon equations. -/
@[instance_reducible]
noncomputable def braidedCategory (hR : S.Hexagon R)
    (hR' : S.Hexagon fun x y z => (R y x z)⁻¹) : BraidedCategory S.Cat where
  braiding X Y := braidIso hcomm R X Y
  braiding_naturality_right X {_ _} f := braid_naturality hcomm R (𝟙 X) f
  braiding_naturality_left f Z := braid_naturality hcomm R f (𝟙 Z)
  hexagon_forward := braid_hexagon hcomm R hR
  hexagon_reverse X Y Z := by
    let β' : ∀ U V : S.Cat,
      U ⊗ V ≅ V ⊗ U := fun U V => braidIso hcomm (fun x y z => (R y x z)⁻¹) U V
    have hβ : ∀ U V : S.Cat, (β' U V).inv = (braidIso hcomm R V U).hom := fun U V =>
      braid_inv hcomm R U V
    have h := braid_hexagon hcomm _ hR' Z X Y
    have h' : α_ Z X Y ≪≫ β' Z (X ⊗ Y) ≪≫ α_ X Y Z =
        whiskerRightIso (β' Z X) Y ≪≫ α_ X Z Y ≪≫ whiskerLeftIso X (β' Z Y) := Iso.ext h
    have hi := congrArg Iso.inv h'
    simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, hβ] at hi
    exact (Category.assoc _ _ _).symm.trans hi

end Canon.FusionSymbols
