/-
String links given by closures of stable pure braids commute with the turns of the framings of
their strands.
-/
import Canon.Lemmas.Tangle.StrandTwists
import Canon.Lemmas.Tangle.ShortCircuitClosure
import Canon.Tangle.StableShortCircuit
import Canon.Lemmas.Pivotal.FullTwist
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Turns of framings slide along string links

A tensor product of endomorphisms of the single letters of a word (`IsLetterwise`) slides
through the crossings of a pure braid drawn on the word, by naturality of the braiding, and an
invertible endomorphism of a column slides around the bends of a zigzag when the dual columns
carry the mate of its inverse. So full turns of the framings may be moved from the bottom to the
top of the closure of a stable pure braid (`strandTwists_comp_framedStableShortCircuitClosure`).
-/

open CategoryTheory MonoidalCategory

namespace Pivotal

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : C)

/-- The endomorphism of a zigzag object with `t` on the factors `X` and `w` on the factors
`Y`. -/
def zigzagMap (t : X ⟶ X) (w : Y ⟶ Y) : (k : ℕ) → (zigzagObj X Y k ⟶ zigzagObj X Y k)
  | 0 => t
  | k + 1 => zigzagMap t w k ⊗ₘ (w ⊗ₘ t)

variable [ExactPairing X Y] {t u : X ⟶ X} {w : Y ⟶ Y}

/-- An endomorphism slides up through the lower arcs of a zigzag. -/
theorem zigzagCups_comp_zigzagMap (hut : u ≫ t = 𝟙 X)
    (hw : η_ X Y ≫ X ◁ w = η_ X Y ≫ u ▷ Y) :
    ∀ k : ℕ, zigzagCups X Y k ≫ zigzagMap X Y t w k = t ≫ zigzagCups X Y k
  | 0 => (Category.id_comp _).trans (Category.comp_id _).symm
  | k + 1 => by
    have h1 : (η_ X Y ≫ zigzagCups X Y k ▷ Y) ≫ (zigzagMap X Y t w k ⊗ₘ w) =
        η_ X Y ≫ zigzagCups X Y k ▷ Y := by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
        zigzagCups_comp_zigzagMap hut hw k, ← whisker_exchange, reassoc_of% hw,
        ← comp_whiskerRight, ← Category.assoc u, hut, Category.id_comp]
    show ((λ_ X).inv ≫ (η_ X Y ≫ zigzagCups X Y k ▷ Y) ▷ X ≫ (α_ (zigzagObj X Y k) Y X).hom) ≫
      (zigzagMap X Y t w k ⊗ₘ (w ⊗ₘ t)) =
      t ≫ (λ_ X).inv ≫ (η_ X Y ≫ zigzagCups X Y k ▷ Y) ▷ X ≫ (α_ (zigzagObj X Y k) Y X).hom
    rw [Category.assoc, Category.assoc, ← associator_naturality, ← Category.assoc (_ ▷ X),
      ← tensorHom_id, tensorHom_comp_tensorHom, h1, Category.id_comp, MonoidalCategory.tensorHom_def', tensorHom_id,
      leftUnitor_inv_naturality_assoc, Category.assoc]

/-- An endomorphism slides up through the upper arcs of a zigzag. -/
theorem zigzagMap_comp_zigzagCaps (htu : t ≫ u = 𝟙 X)
    (hw : w ▷ X ≫ ε_ X Y = Y ◁ u ≫ ε_ X Y) :
    ∀ k : ℕ, zigzagMap X Y t w k ≫ zigzagCaps X Y k = zigzagCaps X Y k ≫ t
  | 0 => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1 => by
    have h1 : (w ⊗ₘ t) ≫ ε_ X Y = ε_ X Y := by
      rw [MonoidalCategory.tensorHom_def', Category.assoc, hw, ← whiskerLeft_comp_assoc, htu, whiskerLeft_id,
        Category.id_comp]
    show (zigzagMap X Y t w k ⊗ₘ (w ⊗ₘ t)) ≫ (zigzagCaps X Y k ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom =
      ((zigzagCaps X Y k ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom) ≫ t
    rw [tensorHom_comp_tensorHom_assoc, zigzagMap_comp_zigzagCaps htu hw k, h1, Category.assoc,
      ← rightUnitor_naturality, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

end Pivotal

namespace TangleB

namespace FT

/-! ### Tensor products of endomorphisms of single letters -/

/-- The endomorphism `φ` of a word is a tensor product of endomorphisms of its letters. -/
inductive IsLetterwise : ∀ w : List Bool, (of w ⟶ of w) → Prop
  | nil : IsLetterwise [] (𝟙 (of []))
  | cons (s : Bool) (e : of [s] ⟶ of [s]) {v : List Bool} {φ : of v ⟶ of v}
      (h : IsLetterwise v φ) : IsLetterwise (s :: v) (e ⊗ₘ φ)

/-- The tensor product of the endomorphisms `g j s` over the places `j` of a word with the
letter `s` there. -/
noncomputable def letterTensor :
    (w : List Bool) → (ℕ → ∀ s : Bool, (of [s] ⟶ of [s])) → (of w ⟶ of w)
  | [], _ => 𝟙 _
  | s :: v, g => (g 0 s ⊗ₘ letterTensor v fun j => g (j + 1))

theorem IsLetterwise.exists_eq_letterTensor {w : List Bool} {φ : of w ⟶ of w}
    (h : IsLetterwise w φ) : ∃ g, φ = letterTensor w g := by
  induction h with
  | nil => exact ⟨fun _ s => 𝟙 (of [s]), rfl⟩
  | @cons s e v φ _ ih =>
    obtain ⟨g, rfl⟩ := ih
    refine ⟨fun j => if j = 0 then Function.update (fun b => 𝟙 (of [b])) s e else g (j - 1), ?_⟩
    simp [letterTensor]

theorem IsLetterwise.single (s : Bool) (e : of [s] ⟶ of [s]) : IsLetterwise [s] e := by
  have h := IsLetterwise.cons s e .nil
  have he : e ⊗ₘ 𝟙 (of []) = e := (tensorHom_id e _).trans
    ((whiskerRight_id e).trans ((Category.id_comp _).trans (Category.comp_id _)))
  exact he ▸ h

theorem IsLetterwise.tensorHom {u v : List Bool} {φ : of u ⟶ of u} {ψ : of v ⟶ of v}
    (hu : IsLetterwise u φ) (hv : IsLetterwise v ψ) :
    IsLetterwise (u ++ v) (φ ⊗ₘ ψ : of u ⊗ of v ⟶ of u ⊗ of v) := by
  induction hu with
  | nil =>
    have he : (𝟙 (of []) ⊗ₘ ψ : of v ⟶ of v) = ψ := (id_tensorHom _ ψ).trans
      ((id_whiskerLeft ψ).trans ((Category.id_comp _).trans (Category.comp_id _)))
    exact he.symm ▸ hv
  | @cons s e u φ _ ih =>
    have he : ((e ⊗ₘ φ) ⊗ₘ ψ : of (s :: (u ++ v)) ⟶ of (s :: (u ++ v))) = e ⊗ₘ (φ ⊗ₘ ψ) :=
      (Category.comp_id _).symm.trans ((associator_naturality e φ ψ).trans (Category.id_comp _))
    exact he.symm ▸ IsLetterwise.cons s e ih

/-- The mate of a tensor product of endomorphisms of letters is one on the dual word. -/
theorem IsLetterwise.rightAdjointMate {v : List Bool} {φ : of v ⟶ of v}
    (h : IsLetterwise v φ) :
    IsLetterwise ((of v)ᘁ : FT) (CategoryTheory.rightAdjointMate φ) := by
  induction h with
  | nil =>
    have he : CategoryTheory.rightAdjointMate (𝟙 (of [])) = 𝟙 ((of [])ᘁ) := rightAdjointMate_id
    exact he.symm ▸ IsLetterwise.nil
  | @cons s e v φ _ ih =>
    let _ := strandPairing s
    have he := Pivotal.rightMate_tensorHom (of [s]) (of [!s]) (of [s]) (of [!s]) (of v) ((of v)ᘁ)
      (of v) ((of v)ᘁ) e φ
    have h2 := ih.tensorHom (IsLetterwise.single (!s)
      (Pivotal.rightMate (of [s]) (of [!s]) (of [s]) (of [!s]) e))
    exact Eq.mp (congrArg (IsLetterwise _) he.symm) h2

theorem isLetterwise_strandTwists : ∀ (m : ℕ) (a : Fin m → ℤ),
    IsLetterwise (List.replicate m true) (strandTwists m a)
  | 0, _ => IsLetterwise.nil
  | m + 1, a => IsLetterwise.cons true _ (isLetterwise_strandTwists m fun i => a i.succ)

/-! ### Pure braids commute with them -/

theorem letterTensor_comp_crossAt : ∀ (i : ℕ) (v : List Bool), i + 1 < v.length →
    ∀ g : ℕ → ∀ s : Bool, (of [s] ⟶ of [s]),
      letterTensor v g ≫ crossAt true i v =
        crossAt true i v ≫ letterTensor (swapAt i v) fun j => g (swapNat i j)
  | 0, a :: b :: v, _, g => by
    show (g 0 a ⊗ₘ (g 1 b ⊗ₘ letterTensor v fun j => g (j + 1 + 1)) :
          of (a :: b :: v) ⟶ of (a :: b :: v)) ≫
        (cross true a b ▷ of v : of (a :: b :: v) ⟶ of (b :: a :: v)) =
      (cross true a b ▷ of v : of (a :: b :: v) ⟶ of (b :: a :: v)) ≫
        (g 1 b ⊗ₘ (g 0 a ⊗ₘ letterTensor v fun j => g (j + 1 + 1)) :
          of (b :: a :: v) ⟶ of (b :: a :: v))
    generalize letterTensor v (fun j => g (j + 1 + 1)) = T
    have hl : (g 0 a ⊗ₘ (g 1 b ⊗ₘ T) : of (a :: b :: v) ⟶ of (a :: b :: v)) =
        (g 0 a ⊗ₘ g 1 b) ⊗ₘ T :=
      ((Category.comp_id _).symm.trans
        ((associator_naturality _ _ _).trans (Category.id_comp _))).symm
    have hr : (g 1 b ⊗ₘ (g 0 a ⊗ₘ T) : of (b :: a :: v) ⟶ of (b :: a :: v)) =
        (g 1 b ⊗ₘ g 0 a) ⊗ₘ T :=
      ((Category.comp_id _).symm.trans
        ((associator_naturality _ _ _).trans (Category.id_comp _))).symm
    rw [hl, hr]
    show ((g 0 a ⊗ₘ g 1 b) ⊗ₘ T) ≫ (β_ (of [a]) (of [b])).hom ▷ of v =
      (β_ (of [a]) (of [b])).hom ▷ of v ≫ ((g 1 b ⊗ₘ g 0 a) ⊗ₘ T)
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      BraidedCategory.braiding_naturality, Category.comp_id, Category.id_comp]
  | i + 1, a :: v, h, g => by
    have ih := letterTensor_comp_crossAt i v (by simpa using h) fun j => g (j + 1)
    have h0 : swapNat (i + 1) 0 = 0 := by simp [swapNat]
    have hs : (fun j => g (swapNat (i + 1) (j + 1))) = fun j => g (swapNat i j + 1) := by
      funext j
      congr 1
      unfold swapNat
      split_ifs <;> omega
    show (g 0 a ⊗ₘ letterTensor v fun j => g (j + 1)) ≫ of [a] ◁ crossAt true i v =
      of [a] ◁ crossAt true i v ≫ (g (swapNat (i + 1) 0) a ⊗ₘ
        letterTensor (swapAt i v) fun j => g (swapNat (i + 1) (j + 1)))
    rw [h0, hs, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih,
      Category.comp_id, Category.id_comp]
  | 0, [], h, _ => by simp at h
  | 0, [_], h, _ => by simp at h
  | _ + 1, [], h, _ => by simp at h

/-- A morphism to a word followed by the endomorphisms `g` of the letters. -/
noncomputable def WordHom.followedBy {u : FT} {n : ℕ} (g : ℕ → ∀ s : Bool, (of [s] ⟶ of [s]))
    (x : WordHom u n) : WordHom u n :=
  ⟨x.1, x.2 ≫ letterTensor x.1.1 g⟩

/-- A braid carries the endomorphisms of the letters along its strands. -/
theorem braidAction_followedBy {u : FT} {n : ℕ} (β : Braid.BraidGroup n)
    (g : ℕ → ∀ s : Bool, (of [s] ⟶ of [s])) (x : WordHom u n) :
    braidAction u n β (WordHom.followedBy g x) =
      WordHom.followedBy (fun j => g (Equiv.Perm.viaEmbeddingHom Fin.valEmbedding
        (Braid.BraidGroup.toPerm n β)⁻¹ j)) (braidAction u n β x) := by
  have hβ : β ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    exact Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction generalizing g x with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have hi := i.2
    have hp : (Braid.BraidGroup.toPerm n (Braid.BraidGroup.σ i))⁻¹ =
        Braid.BraidGroup.adjSwap n i := by
      unfold Braid.BraidGroup.toPerm
      rw [Braid.BraidGroup.lift_σ]
      unfold Braid.BraidGroup.adjSwap
      exact Equiv.swap_inv _ _
    have hg : (fun j => g (Equiv.Perm.viaEmbeddingHom Fin.valEmbedding
        (Braid.BraidGroup.toPerm n (Braid.BraidGroup.σ i))⁻¹ j)) = fun j => g (swapNat i.val j) := by
      funext j
      congr 1
      rw [hp, Equiv.Perm.viaEmbeddingHom_apply]
      by_cases hj : j < n
      · refine (Equiv.Perm.viaEmbedding_apply _ Fin.valEmbedding ⟨j, hj⟩).trans ?_
        unfold swapNat Braid.BraidGroup.adjSwap
        rw [Equiv.swap_apply_def]
        split_ifs <;> simp_all [Fin.ext_iff]
      · rw [Equiv.Perm.viaEmbedding_apply_of_notMem]
        · unfold swapNat
          split_ifs <;> omega
        · rintro ⟨k, rfl⟩
          exact hj k.2
    rw [braidAction_σ, braidAction_σ, hg]
    refine WordHom.ext_of_eq (congrArg (Sigma.mk (swapAt i.val x.1.1)) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (fun f => x.2 ≫ f)
      (letterTensor_comp_crossAt i.val x.1.1 (by rw [x.1.2]; omega) g)).trans
        (Category.assoc _ _ _).symm)
  | one => simp
  | mul a b _ _ iha ihb =>
    rw [map_mul, Equiv.Perm.mul_apply, ihb, iha, map_mul, mul_inv_rev, map_mul,
      Equiv.Perm.mul_apply]
    rfl
  | inv a _ iha =>
    apply (braidAction u n a).injective
    rw [iha]
    simp only [map_inv, inv_inv, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]

/-- A pure braid drawn on a word commutes with a tensor product of endomorphisms of the
letters. -/
theorem IsLetterwise.comp_colouredBraid {v : List Bool} {φ : of v ⟶ of v}
    (hφ : IsLetterwise v φ) {n : ℕ} (h : v.length = n) (β : ↥(Braid.PureBraidGroup n)) :
    φ ≫ colouredBraid v h β = colouredBraid v h β ≫ φ := by
  obtain ⟨g, rfl⟩ := hφ.exists_eq_letterTensor
  have h1 := braidAction_followedBy β.1 g (⟨⟨v, h⟩, 𝟙 (of v)⟩ : WordHom (of v) n)
  have hβ : Braid.BraidGroup.toPerm n β.1 = 1 := β.2
  rw [hβ, inv_one, map_one, braidAction_id] at h1
  have h2 : (WordHom.followedBy g (⟨⟨v, h⟩, 𝟙 (of v)⟩ : WordHom (of v) n)) =
      ⟨⟨v, h⟩, letterTensor v g⟩ :=
    congrArg (Sigma.mk (⟨v, h⟩ : {v : List Bool // v.length = n})) (Category.id_comp _)
  rw [h2, braidAction_pure] at h1
  exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2

/-! ### Closures -/

/-- Turns of the framings may be moved from the bottom of a short-circuit closure to its top. -/
theorem strandTwists_comp_framedShortCircuitClosure (m k : ℕ)
    (β : ↥(Braid.PureBraidGroup ((2 * k + 1) * m))) (a : Fin m → ℤ) :
    strandTwists m a ≫ framedShortCircuitClosure m k β =
      framedShortCircuitClosure m k β ≫ strandTwists m a := by
  have hmap : ∀ j : ℕ, IsLetterwise (shortCircuitWord m j)
      (Pivotal.zigzagMap (of (List.replicate m true)) (of (List.replicate m true))ᘁ
        (strandTwists m a) (rightAdjointMate (strandTwists m (-a))) j) := by
    intro j
    induction j with
    | zero => exact isLetterwise_strandTwists m a
    | succ j ih =>
      exact ih.tensorHom ((isLetterwise_strandTwists m (-a)).rightAdjointMate.tensorHom
        (isLetterwise_strandTwists m a))
  have h1 : strandTwists m (-a) ≫ strandTwists m a = 𝟙 (of (List.replicate m true)) := by
    rw [strandTwists_comp, neg_add_cancel, strandTwists_zero]
  have hη := Pivotal.coevaluation_rightMate (of (List.replicate m true))
    (of (List.replicate m true))ᘁ (of (List.replicate m true)) (of (List.replicate m true))ᘁ
    (strandTwists m (-a))
  have hε := Pivotal.rightMate_evaluation (of (List.replicate m true))
    (of (List.replicate m true))ᘁ (of (List.replicate m true)) (of (List.replicate m true))ᘁ
    (strandTwists m (-a))
  rw [framedShortCircuitClosure_eq, ← Category.assoc,
    ← Pivotal.zigzagCups_comp_zigzagMap _ _ h1 hη k, Category.assoc, Category.assoc,
    Category.assoc, ← Pivotal.zigzagMap_comp_zigzagCaps _ _ (strandTwists_comp_neg m a) hε k]
  refine congrArg (fun f => Pivotal.zigzagCups _ _ k ≫ f) ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg
    (fun f => f ≫ Pivotal.zigzagCaps _ _ k)
      ((hmap k).comp_colouredBraid (length_shortCircuitWord m k) β)).trans
        (Category.assoc _ _ _))

/-- Turns of the framings may be moved from the bottom of a string link, the closure of a stable
pure braid, to its top. -/
theorem strandTwists_comp_framedStableShortCircuitClosure (m : ℕ)
    (x : Braid.StablePureBraidGroup m) (a : Fin m → ℤ) :
    strandTwists m a ≫ framedStableShortCircuitClosure m x =
      framedStableShortCircuitClosure m x ≫ strandTwists m a := by
  obtain ⟨k, b, rfl⟩ := Braid.StablePureBraidGroup.exists_of_eq x
  exact strandTwists_comp_framedShortCircuitClosure m k b a

end FT

end TangleB
