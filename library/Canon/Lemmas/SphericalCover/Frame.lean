/-
The spherical cover over a normalised frame: the double mate is an involution, morphisms are
regular, and the members of the frame with their two structures generate.
-/
import Canon.Lemmas.SphericalCover.Pivotal
import Canon.Lemmas.SquaredNorm.Involution
import Canon.Lemmas.SquaredNorm.Frame
import Canon.Lemmas.SquaredNorm.Rescale

/-!
# The spherical cover over a normalised frame

Let `X` be a normalised frame of a linear monoidal category `C`
(`SquaredNorm.IsNormalizedFrame`: split, pairwise disjoint objects with two-sided duals `Y i`
for which both traces of the identity are the same nonzero scalar `d i`) such that every object
of `C` decomposes into members of `X`.

* `TensorCat.SphericalCover.twist_twist_hom`: on the morphisms between the underlying objects
  of two objects of the spherical cover, the double mate is an involution.
* `TensorCat.SphericalCover.exists_regular`: if `2` is invertible and every morphism `f` of `C`
  has a `g` with `f ≫ g ≫ f = f`, the same holds in the spherical cover.
* `TensorCat.SphericalCover.frameObj`, `TensorCat.SphericalCover.signObj`: a member `X i` as an
  object of the spherical cover, with its second pairing multiplied by `c`, `c * c = 1`; the
  two objects with `c = 1` and `c = -1`.
* `TensorCat.SphericalCover.exists_signObj_hom_ne_zero`: every nonzero object of the spherical
  cover receives a nonzero morphism from one of these objects.
* `TensorCat.SphericalCover.signObj_injective`: they are pairwise non-isomorphic.
* `TensorCat.SphericalCover.leftTrace_frameObj`, `TensorCat.SphericalCover.rightTrace_frameObj`:
  their two dimensions are `c⁻¹ * d i` and `c * d i`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal

universe w v u

namespace TensorCat

section Rescale

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y']

/-- The mate for a rescaled pairing of the target. -/
theorem rightMate_rescale_target (c : k) (hc : c ≠ 0) (f : X ⟶ Y) :
    @rightMate C _ _ X X' Y Y' _ (SquaredNorm.rescale c hc Y Y') f =
      c • rightMate X X' Y Y' f := by
  unfold rightMate
  change _ ≫ _ ≫ _ ≫ _ ≫ (c • ε_ Y Y') ▷ X' ≫ _ = _
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    Linear.comp_smul, Linear.comp_smul]

/-- The mate for a rescaled pairing of the source. -/
theorem rightMate_rescale_source (c : k) (hc : c ≠ 0) (f : X ⟶ Y) :
    @rightMate C _ _ X X' Y Y' (SquaredNorm.rescale c hc X X') _ f =
      c⁻¹ • rightMate X X' Y Y' f := by
  unfold rightMate
  change _ ≫ Y' ◁ (c⁻¹ • η_ X X') ≫ _ = _
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

end Rescale

namespace SphericalCover

section Frame

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type*} {X Y : I → C} [∀ i, ExactPairing (X i) (Y i)]
  [∀ i, ExactPairing (Y i) (X i)] {d : I → k}

/-- For a normalised frame `X` into which every object decomposes, the double mate is an
involution on the morphisms from a member of the frame to the underlying object of an object of
the spherical cover. -/
theorem twist_twist_of_frame [Fintype I] (hN : SquaredNorm.IsNormalizedFrame X Y d)
    (hD : ∀ V : C, Nonempty (SquaredNorm.Decomp X V)) (A : SphericalCover C) (i : I)
    (f : X i ⟶ A.obj) :
    SquaredNorm.twist (X i) (Y i) A.obj A.dual (SquaredNorm.twist (X i) (Y i) A.obj A.dual f) =
      f := by
  classical
  obtain ⟨D⟩ := hD A.obj
  exact SquaredNorm.twist_twist Y A.dual D hN.frame A.balanced (fun i => hN.isNormalized i)
    (fun i => hN.rightTrace_id_ne_zero i) i f

/-- For a normalised frame `X` into which every object decomposes, the double mate is an
involution on the morphisms between the underlying objects of two objects of the spherical
cover. -/
theorem twist_twist_hom [Fintype I] (hN : SquaredNorm.IsNormalizedFrame X Y d)
    (hD : ∀ V : C, Nonempty (SquaredNorm.Decomp X V)) (A B : SphericalCover C)
    (g : A.obj ⟶ B.obj) :
    SquaredNorm.twist A.obj A.dual B.obj B.dual (SquaredNorm.twist A.obj A.dual B.obj B.dual g) =
      g := by
  obtain ⟨D⟩ := hD A.obj
  have key : ∀ (j : I) (b : Fin (D.m j)), D.ι j b ≫ SquaredNorm.twist A.obj A.dual B.obj B.dual
      (SquaredNorm.twist A.obj A.dual B.obj B.dual g) = D.ι j b ≫ g := by
    intro j b
    conv_lhs => rw [← twist_twist_of_frame hN hD A j (D.ι j b)]
    rw [← SquaredNorm.twist_comp, ← SquaredNorm.twist_comp, twist_twist_of_frame hN hD B]
  calc
    _ = (∑ j, ∑ b, D.π j b ≫ D.ι j b) ≫ SquaredNorm.twist A.obj A.dual B.obj B.dual
        (SquaredNorm.twist A.obj A.dual B.obj B.dual g) := by
      rw [D.total, Category.id_comp]
    _ = (∑ j, ∑ b, D.π j b ≫ D.ι j b) ≫ g := by
      rw [Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Category.assoc, Category.assoc, key]
    _ = g := by
      rw [D.total, Category.id_comp]

/-- For a normalised frame into which every object decomposes, the two mates of the sum of a
morphism between underlying objects of the spherical cover and its double mate agree. -/
theorem matesAgree_add_twist [Fintype I] (hN : SquaredNorm.IsNormalizedFrame X Y d)
    (hD : ∀ V : C, Nonempty (SquaredNorm.Decomp X V)) (A B : SphericalCover C)
    (g : A.obj ⟶ B.obj) :
    MatesAgree A.obj A.dual B.obj B.dual (g + SquaredNorm.twist A.obj A.dual B.obj B.dual g) := by
  rw [matesAgree_iff_twist, SquaredNorm.twist_add, twist_twist_hom hN hD, add_comm]

/-- **Regularity of the spherical cover.** For a normalised frame into which every object
decomposes, over a field in which `2` is invertible, every morphism `f` of the spherical cover
has a morphism `g` of the spherical cover with `f ≫ g ≫ f = f` as soon as this holds in the
underlying category: average a solution with its double mate. -/
theorem exists_regular [Fintype I] (hN : SquaredNorm.IsNormalizedFrame X Y d)
    (hD : ∀ V : C, Nonempty (SquaredNorm.Decomp X V)) (h2 : (2 : k) ≠ 0)
    (hreg : ∀ {V W : C} (f : V ⟶ W), ∃ g : W ⟶ V, f ≫ g ≫ f = f) {A B : SphericalCover C}
    (f : A ⟶ B) : ∃ g : B ⟶ A, f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := hreg f.hom
  refine ⟨⟨(2 : k)⁻¹ • (g + SquaredNorm.twist B.obj B.dual A.obj A.dual g),
    matesAgree_smul _ (matesAgree_add_twist hN hD B A g)⟩, hom_ext ?_⟩
  have hf : SquaredNorm.twist A.obj A.dual B.obj B.dual f.hom = f.hom :=
    (matesAgree_iff_twist f.hom).1 f.agree
  have h1 : f.hom ≫ SquaredNorm.twist B.obj B.dual A.obj A.dual g ≫ f.hom = f.hom := by
    conv_lhs => rw [← hf]
    rw [← SquaredNorm.twist_comp, ← SquaredNorm.twist_comp, hg, hf]
  change f.hom ≫ ((2 : k)⁻¹ • (g + SquaredNorm.twist B.obj B.dual A.obj A.dual g)) ≫ f.hom =
    f.hom
  rw [Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add, hg, h1,
    ← two_smul k f.hom, smul_smul, inv_mul_cancel₀ h2, one_smul]

end Frame

section FrameObj

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type*} {X Y : I → C} [∀ i, ExactPairing (X i) (Y i)]
  [∀ i, ExactPairing (Y i) (X i)] {d : I → k}

/-- The member `X i` of a normalised frame as an object of the spherical cover, with the dual
`Y i` and the second pairing multiplied by a scalar `c` with `c * c = 1`. -/
def frameObj (hN : SquaredNorm.IsNormalizedFrame X Y d) (i : I) (c : k) (hc : c * c = 1) :
    SphericalCover C where
  obj := X i
  dual := Y i
  pairing := inferInstance
  copairing := SquaredNorm.rescale c (left_ne_zero_of_mul_eq_one hc) (Y i) (X i)
  balanced f := by
    rw [SquaredNorm.rightTrace_rescale, SquaredNorm.leftTrace_rescale,
      SquaredNorm.rightTrace_eq_leftTrace (hN.frame.split i) (hN.isNormalized i) f,
      ← eq_inv_of_mul_eq_one_left hc]

/-- A morphism from a member of a normalised frame, with the second pairing multiplied by `c`,
to the underlying object of an object of the spherical cover has agreeing mates exactly when
its double mate is `c` times itself. -/
theorem matesAgree_frameObj_iff (hN : SquaredNorm.IsNormalizedFrame X Y d) (i : I) (c : k)
    (hc : c * c = 1) (A : SphericalCover C) (f : X i ⟶ A.obj) :
    MatesAgree (frameObj hN i c hc).obj (frameObj hN i c hc).dual A.obj A.dual f ↔
      c • SquaredNorm.twist (X i) (Y i) A.obj A.dual f = f := by
  have h : SquaredNorm.twist (frameObj hN i c hc).obj (frameObj hN i c hc).dual A.obj A.dual f =
      c • SquaredNorm.twist (X i) (Y i) A.obj A.dual f :=
    rightMate_rescale_target A.dual A.obj (Y i) (X i) c (left_ne_zero_of_mul_eq_one hc)
      (rightMate (X i) (Y i) A.obj A.dual f)
  constructor
  · intro hm
    exact h.symm.trans ((matesAgree_iff_twist _).1 hm)
  · intro hf
    exact (matesAgree_iff_twist _).2 (h.trans hf)

/-- The double mate of a morphism between two members of a normalised frame whose second
pairings are multiplied by `c` and `c'`. -/
theorem twist_frameObj (hN : SquaredNorm.IsNormalizedFrame X Y d) (i j : I) (c c' : k)
    (hc : c * c = 1) (hc' : c' * c' = 1) (f : X i ⟶ X j) :
    SquaredNorm.twist (frameObj hN i c hc).obj (frameObj hN i c hc).dual
        (frameObj hN j c' hc').obj (frameObj hN j c' hc').dual f =
      (c * c'⁻¹) • SquaredNorm.twist (X i) (Y i) (X j) (Y j) f := by
  have h1 := @rightMate_rescale_target k _ C _ _ _ _ _ _ (Y j) (X j) (Y i) (X i)
    (SquaredNorm.rescale c' (left_ne_zero_of_mul_eq_one hc') (Y j) (X j)) _ c
    (left_ne_zero_of_mul_eq_one hc) (rightMate (X i) (Y i) (X j) (Y j) f)
  have h2 := rightMate_rescale_source (Y j) (X j) (Y i) (X i) c'
    (left_ne_zero_of_mul_eq_one hc') (rightMate (X i) (Y i) (X j) (Y j) f)
  rw [mul_smul]
  exact h1.trans (congrArg (fun g => c • g) h2)

/-- The endomorphisms of a member of a normalised frame, as an object of the spherical cover,
are the scalars. -/
theorem algebraMap_end_frameObj_bijective (hN : SquaredNorm.IsNormalizedFrame X Y d) (i : I)
    (c : k) (hc : c * c = 1) :
    Function.Bijective (algebraMap k (End (frameObj hN i c hc))) := by
  constructor
  · intro a b hab
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hab
    exact (hN.frame.split i).smul_id_injective (congrArg Hom.hom hab)
  · intro f
    obtain ⟨a, ha⟩ := (hN.frame.split i).exists_smul (Hom.hom f)
    refine ⟨a, hom_ext ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact ha.symm

/-- The left trace of the identity of a member of a normalised frame whose second pairing is
multiplied by `c`, in the spherical cover. -/
theorem leftTrace_frameObj (hN : SquaredNorm.IsNormalizedFrame X Y d) (i : I) (c : k)
    (hc : c * c = 1) :
    leftTrace (frameObj hN i c hc) (dualObj (frameObj hN i c hc)) (𝟙 (frameObj hN i c hc)) =
      (c⁻¹ * d i) • 𝟙 (𝟙_ (SphericalCover C)) := by
  refine hom_ext ?_
  change @leftTrace C _ _ (X i) (Y i) _
    (SquaredNorm.rescale c (left_ne_zero_of_mul_eq_one hc) (Y i) (X i)) (𝟙 (X i)) =
    (c⁻¹ * d i) • 𝟙 (𝟙_ C)
  rw [SquaredNorm.leftTrace_rescale, hN.leftTrace_id, smul_smul]

/-- The right trace of the identity of a member of a normalised frame whose second pairing is
multiplied by `c`, in the spherical cover. -/
theorem rightTrace_frameObj (hN : SquaredNorm.IsNormalizedFrame X Y d) (i : I) (c : k)
    (hc : c * c = 1) :
    rightTrace (frameObj hN i c hc) (dualObj (frameObj hN i c hc)) (𝟙 (frameObj hN i c hc)) =
      (c * d i) • 𝟙 (𝟙_ (SphericalCover C)) := by
  refine hom_ext ?_
  change @rightTrace C _ _ (X i) (Y i) _
    (SquaredNorm.rescale c (left_ne_zero_of_mul_eq_one hc) (Y i) (X i)) (𝟙 (X i)) =
    (c * d i) • 𝟙 (𝟙_ C)
  rw [SquaredNorm.rightTrace_rescale, hN.rightTrace_id, smul_smul]

/-- The two objects of the spherical cover over the member `X i` of a normalised frame: the
second pairing is kept for `true` and negated for `false`. -/
def signObj (hN : SquaredNorm.IsNormalizedFrame X Y d) (t : I × Bool) : SphericalCover C :=
  frameObj hN t.1 (if t.2 then 1 else -1) (by split_ifs <;> simp)

/-- **Generators of the spherical cover.** For a normalised frame into which every object
decomposes, over a field in which `2` is invertible, every nonzero object of the spherical
cover receives a nonzero morphism from a member of the frame with one of its two structures:
a nonzero morphism from a member is the half-sum of an eigenvector of the double mate for `1`
and one for `-1`. -/
theorem exists_signObj_hom_ne_zero [Fintype I] (hN : SquaredNorm.IsNormalizedFrame X Y d)
    (hD : ∀ V : C, Nonempty (SquaredNorm.Decomp X V)) (h2 : (2 : k) ≠ 0) (A : SphericalCover C)
    (hA : 𝟙 A ≠ 0) : ∃ (t : I × Bool) (f : signObj hN t ⟶ A), f ≠ 0 := by
  obtain ⟨D⟩ := hD A.obj
  have hA' : 𝟙 A.obj ≠ 0 := fun h0 => hA (hom_ext h0)
  obtain ⟨i, ⟨a⟩⟩ : ∃ i, Nonempty (Fin (D.m i)) := by
    by_contra hcon
    apply hA'
    rw [← D.total]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : IsEmpty (Fin (D.m i)) := not_nonempty_iff.1 fun hne => hcon ⟨i, hne⟩
    exact Finset.sum_of_isEmpty _
  have hι : D.ι i a ≠ 0 := by
    intro h0
    apply (hN.frame.split i).id_ne_zero
    have h1 := D.ι_π i a a
    rw [if_pos rfl, h0, zero_comp] at h1
    exact h1.symm
  have htt := twist_twist_of_frame hN hD A i (D.ι i a)
  by_cases hp : D.ι i a + SquaredNorm.twist (X i) (Y i) A.obj A.dual (D.ι i a) = 0
  · refine ⟨(i, false), ⟨D.ι i a +
      (-1 : k) • SquaredNorm.twist (X i) (Y i) A.obj A.dual (D.ι i a), ?_⟩, ?_⟩
    · refine (matesAgree_frameObj_iff hN i _ _ A _).2 ?_
      rw [if_neg (by simp), SquaredNorm.twist_add, SquaredNorm.twist_smul, htt, smul_add,
        smul_smul, neg_one_mul, neg_neg, one_smul, add_comm]
    · intro h0
      have h1 : D.ι i a + (-1 : k) • SquaredNorm.twist (X i) (Y i) A.obj A.dual (D.ι i a) = 0 :=
        congrArg Hom.hom h0
      rw [eq_neg_of_add_eq_zero_right hp, neg_smul, one_smul, neg_neg, ← two_smul k] at h1
      rcases smul_eq_zero.1 h1 with h3 | h3
      · exact h2 h3
      · exact hι h3
  · refine ⟨(i, true), ⟨D.ι i a + SquaredNorm.twist (X i) (Y i) A.obj A.dual (D.ι i a), ?_⟩,
      fun h0 => hp (congrArg Hom.hom h0)⟩
    refine (matesAgree_frameObj_iff hN i _ _ A _).2 ?_
    rw [if_pos rfl, one_smul, SquaredNorm.twist_add, htt, add_comm]

/-- A nonzero morphism of the spherical cover between the two structures with scalars `c` and
`c'` on a member of a normalised frame forces `c = c'`. -/
theorem eq_of_frameObj_hom_ne_zero (hN : SquaredNorm.IsNormalizedFrame X Y d) (i : I) (c c' : k)
    (hc : c * c = 1) (hc' : c' * c' = 1) (f : frameObj hN i c hc ⟶ frameObj hN i c' hc')
    (hf : f ≠ 0) : c = c' := by
  let u : X i ⟶ X i := f.hom
  obtain ⟨a, ha⟩ := (hN.frame.split i).exists_smul u
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hf
    refine hom_ext ?_
    change u = 0
    rw [ha, zero_smul]
  have h1 : SquaredNorm.twist (frameObj hN i c hc).obj (frameObj hN i c hc).dual
      (frameObj hN i c' hc').obj (frameObj hN i c' hc').dual u = u :=
    (matesAgree_iff_twist f.hom).1 f.agree
  have h3 : SquaredNorm.twist (X i) (Y i) (X i) (Y i) u = u := by
    rw [ha, SquaredNorm.twist_smul, SquaredNorm.twist_id]
  have h4 : ((c * c'⁻¹) * a) • 𝟙 (X i) = a • 𝟙 (X i) := by
    rw [mul_smul, ← ha]
    have h := (twist_frameObj hN i i c c' hc hc' u).symm.trans h1
    rw [h3] at h
    exact h
  have h5 := (hN.frame.split i).smul_id_injective h4
  have h6 : c * c'⁻¹ = 1 := mul_right_cancel₀ ha0 (h5.trans (one_mul a).symm)
  exact eq_of_mul_inv_eq_one h6

/-- Over a field in which `2` is invertible, the objects of the spherical cover over the
members of a normalised frame, with their two structures, are pairwise non-isomorphic. -/
theorem signObj_injective (hN : SquaredNorm.IsNormalizedFrame X Y d) (h2 : (2 : k) ≠ 0)
    (t t' : I × Bool) (h : Nonempty (signObj hN t ≅ signObj hN t')) : t = t' := by
  obtain ⟨e⟩ := h
  obtain ⟨i, s⟩ := t
  obtain ⟨j, s'⟩ := t'
  let u : X i ⟶ X j := e.hom.hom
  let v : X j ⟶ X i := e.inv.hom
  have he : u ≫ v = 𝟙 (X i) := congrArg Hom.hom e.hom_inv_id
  have hij : i = j := by
    by_contra hne
    apply (hN.frame.split i).id_ne_zero
    rw [← he, hN.frame.disjoint i j hne u, zero_comp]
  subst hij
  have hne : e.hom ≠ 0 := by
    intro h0
    apply (hN.frame.split i).id_ne_zero
    have h1 : u = 0 := congrArg Hom.hom h0
    rw [← he, h1, zero_comp]
  have h6 := eq_of_frameObj_hom_ne_zero hN i _ _ _ _ e.hom hne
  have h7 : (-1 : k) ≠ 1 := by
    intro h8
    apply h2
    rw [← one_add_one_eq_two]
    nth_rewrite 1 [← h8]
    exact neg_add_cancel 1
  cases s <;> cases s'
  · rfl
  · exact absurd (by simpa using h6) h7
  · exact absurd (by simpa using h6.symm) h7
  · rfl

end FrameObj

end SphericalCover

end TensorCat
