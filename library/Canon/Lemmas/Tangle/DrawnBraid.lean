/-
Morphisms of framed tangles drawn by braids, and the braids that draw the braidings.
-/
import Canon.Lemmas.Tangle.ColouredBraidShift

/-!
# Morphisms drawn by braids

A braid on `n` strands can be drawn on every word of `n` letters. The morphisms drawn in this way
contain the identities, the associators and the braidings, and they are closed under composition
and under adding vertical strands. The braidings of the words of `p` letters with the words of `q`
letters are drawn by one braid, which does not depend on the letters.

## Main definitions and results

* `TangleB.FT.Draws`: the morphism `f` is the braid `β` drawn on its source.
* `TangleB.FT.exists_draws_braiding`: the braidings.
* `TangleB.FT.exists_draws_braiding_comp_braiding`: the full twists of two words are drawn by a pure
  braid.
-/

open CategoryTheory MonoidalCategory

namespace TangleB.FT

variable {n N : ℕ}

/-- The number of letters of a word, as an object of the category of framed tangles. -/
def len (v : FT) : ℕ := List.length (α := Bool) v

/-- The number of letters of two words side by side. -/
theorem len_tensor (v w : FT) : len (v ⊗ w) = len v + len w :=
  List.length_append

/-- A letter is a word of one letter. -/
theorem len_singleton (a : Bool) : len (of [a]) = 1 := rfl

/-- The empty word has no letters. -/
theorem len_unit : len (𝟙_ FT) = 0 := rfl

/-- The braid `β` on `n` strands, drawn on the word `v` of `n` letters, is the morphism `f` to
the word `w`. -/
def Draws (β : Braid.BraidGroup n) {v w : FT} (f : v ⟶ w) : Prop :=
  ∃ (hv : len v = n) (hw : len w = n), braidAction v n β ⟨⟨v, hv⟩, 𝟙 v⟩ = ⟨⟨w, hw⟩, f⟩

/-- A drawn braid acts on the morphisms to its source by composition. -/
theorem Draws.act {β : Braid.BraidGroup n} {v w : FT} {f : v ⟶ w} (h : Draws β f) {u : FT}
    (g : u ⟶ v) (hv : len v = n) (hw : len w = n) :
    braidAction u n β ⟨⟨v, hv⟩, g⟩ = ⟨⟨w, hw⟩, g ≫ f⟩ := by
  obtain ⟨hv', hw', h⟩ := h
  have h1 := braidAction_precomp g β ⟨⟨v, hv⟩, 𝟙 v⟩
  rw [h] at h1
  refine Eq.trans (congrArg (braidAction u n β) ?_) h1
  exact congrArg (Sigma.mk (⟨v, hv⟩ : {v : List Bool // v.length = n})) (Category.comp_id g).symm

/-- A braid draws at most one morphism between two words. -/
theorem Draws.unique {β : Braid.BraidGroup n} {v w : FT} {f g : v ⟶ w} (hf : Draws β f)
    (hg : Draws β g) : f = g := by
  obtain ⟨hv, hw, hf⟩ := hf
  obtain ⟨_, _, hg⟩ := hg
  rw [hf] at hg
  exact eq_of_heq (Sigma.mk.inj_iff.1 hg).2

/-- A braid on `n` strands can be drawn on every word of `n` letters. -/
theorem exists_draws (β : Braid.BraidGroup n) (v : FT) (hv : len v = n) :
    ∃ (w : FT) (f : v ⟶ w), Draws β f :=
  ⟨_, _, hv, (braidAction v n β ⟨⟨v, hv⟩, 𝟙 v⟩).1.2, rfl⟩

/-- The product of two braids draws the composition, the right factor first. -/
theorem Draws.comp {β γ : Braid.BraidGroup n} {v w x : FT} {f : v ⟶ w} {g : w ⟶ x}
    (hf : Draws β f) (hg : Draws γ g) : Draws (γ * β) (f ≫ g) := by
  obtain ⟨hv, hw, hf⟩ := hf
  obtain ⟨hw', hx, hg'⟩ := id hg
  refine ⟨hv, hx, ?_⟩
  rw [map_mul, Equiv.Perm.mul_apply, hf]
  exact hg.act f hw hx

/-- The trivial braid draws the identity. -/
theorem draws_one (v : FT) (hv : len v = n) : Draws (1 : Braid.BraidGroup n) (𝟙 v) :=
  ⟨hv, hv, by rw [map_one]; rfl⟩

/-- A drawn braid is an isomorphism, and the inverse braid draws its inverse. -/
theorem Draws.symm {β : Braid.BraidGroup n} {v w : FT} {f : v ⟶ w} (hf : Draws β f) :
    ∃ g : w ⟶ v, f ≫ g = 𝟙 v ∧ g ≫ f = 𝟙 w ∧ Draws β⁻¹ g := by
  obtain ⟨hv, hw, hf'⟩ := id hf
  have h1 : braidAction v n β⁻¹ ⟨⟨w, hw⟩, f⟩ = ⟨⟨v, hv⟩, 𝟙 v⟩ := by
    rw [← hf', map_inv]
    exact Equiv.symm_apply_apply _ _
  have h2 := braidAction_precomp f β⁻¹ ⟨⟨w, hw⟩, 𝟙 w⟩
  have h3 : WordHom.precomp f (⟨⟨w, hw⟩, 𝟙 w⟩ : WordHom w n) = ⟨⟨w, hw⟩, f⟩ :=
    congrArg (Sigma.mk (⟨w, hw⟩ : {v : List Bool // v.length = n})) (Category.comp_id f)
  rw [h3, h1] at h2
  obtain ⟨⟨⟨v', hv'⟩, g⟩, hg⟩ : ∃ y, braidAction w n β⁻¹ ⟨⟨w, hw⟩, 𝟙 w⟩ = y := ⟨_, rfl⟩
  rw [hg] at h2
  obtain ⟨h4, h5⟩ := Sigma.mk.inj_iff.1 h2
  obtain rfl : v = v' := congrArg Subtype.val h4
  have h6 : 𝟙 v = f ≫ g := eq_of_heq h5
  refine ⟨g, h6.symm, ?_, hw, hv, hg⟩
  have h7 := hf.act g hv hw
  have h8 : braidAction w n β ⟨⟨v, hv⟩, g⟩ = ⟨⟨w, hw⟩, 𝟙 w⟩ := by
    rw [← hg, map_inv]
    exact Equiv.apply_symm_apply _ _
  rw [h8] at h7
  exact (eq_of_heq (Sigma.mk.inj_iff.1 h7).2).symm

/-- The inverse of a drawn braid is drawn by the inverse braid. -/
theorem Draws.symm_of_comp {β : Braid.BraidGroup n} {v w : FT} {f : v ⟶ w} {g : w ⟶ v}
    (h : Draws β f) (e : f ≫ g = 𝟙 v) : Draws β⁻¹ g := by
  obtain ⟨g', -, e', hg⟩ := h.symm
  rwa [← Category.id_comp g, ← e', Category.assoc, e, Category.comp_id]

/-- The trivial braid draws the identification of equal words. -/
theorem draws_eqToHom {v w : FT} (e : v = w) (hv : len v = n) :
    Draws (1 : Braid.BraidGroup n) (eqToHom e) := by
  subst e
  exact draws_one v hv

/-- Vertical strands on the left of a drawn braid. -/
theorem Draws.whiskerLeft {β : Braid.BraidGroup n} {v w : FT} {f : v ⟶ w} (hf : Draws β f)
    (x : FT) (h : len x + n ≤ N) (hN : len x + n = N) :
    Draws (Braid.BraidGroup.shiftHom (len x) h β) (x ◁ f) := by
  obtain ⟨hv, hw, hf⟩ := hf
  refine ⟨(len_tensor x v).trans (hv ▸ hN), (len_tensor x w).trans (hw ▸ hN), ?_⟩
  have h1 := braidAction_prepend (u := v) (Braid.BraidGroup.shiftHom (len x) h) x
    (fun i => ⟨by have := i.isLt; change i.val + len x < N - 1; omega, by
      rw [Braid.BraidGroup.shiftHom_σ]
      exact congrArg Braid.BraidGroup.σ (Fin.ext (Nat.add_comm _ _))⟩)
    ((Nat.add_comm _ _).trans hN) β ⟨⟨v, hv⟩, 𝟙 v⟩
  rw [hf] at h1
  refine Eq.trans ?_ h1
  refine congrArg (braidAction (x ⊗ v) N (Braid.BraidGroup.shiftHom (len x) h β)) ?_
  exact WordHom.ext_of_eq (congrArg (Sigma.mk (List.append (α := Bool) x v))
    (MonoidalCategory.whiskerLeft_id x v).symm)

/-- Vertical strands on the right of a drawn braid. -/
theorem Draws.whiskerRight {β : Braid.BraidGroup n} {v w : FT} {f : v ⟶ w} (hf : Draws β f)
    (x : FT) (h : 0 + n ≤ N) (hN : n + len x = N) :
    Draws (Braid.BraidGroup.shiftHom 0 h β) (f ▷ x) := by
  obtain ⟨hv, hw, hf⟩ := hf
  refine ⟨(len_tensor v x).trans (hv ▸ hN), (len_tensor w x).trans (hw ▸ hN), ?_⟩
  have h1 := braidAction_append (u := v) (Braid.BraidGroup.shiftHom 0 h)
    (fun i => ⟨by have := i.isLt; omega, by
      rw [Braid.BraidGroup.shiftHom_σ]
      exact congrArg Braid.BraidGroup.σ (Fin.ext (Nat.zero_add _))⟩) x hN β ⟨⟨v, hv⟩, 𝟙 v⟩
  rw [hf] at h1
  refine Eq.trans ?_ h1
  refine congrArg (braidAction (v ⊗ x) N (Braid.BraidGroup.shiftHom 0 h β)) ?_
  exact WordHom.ext_of_eq (congrArg (Sigma.mk (List.append (α := Bool) v x))
    (id_whiskerRight v x).symm)

/-- The trivial braid draws the associators. -/
theorem draws_associator_hom (u v w : FT) (h : len ((u ⊗ v) ⊗ w) = n) :
    Draws (1 : Braid.BraidGroup n) (α_ u v w).hom :=
  draws_eqToHom (List.append_assoc (α := Bool) u v w) h

/-- The trivial braid draws the inverse associators. -/
theorem draws_associator_inv (u v w : FT) (h : len (u ⊗ v ⊗ w) = n) :
    Draws (1 : Braid.BraidGroup n) (α_ u v w).inv :=
  draws_eqToHom (List.append_assoc (α := Bool) u v w).symm h

/-- The trivial braid draws the braiding of a word with the empty word. -/
theorem draws_braiding_unit (x : FT) (h : len (x ⊗ 𝟙_ FT) = n) :
    Draws (1 : Braid.BraidGroup n) (β_ x (𝟙_ FT)).hom := by
  rw [braiding_tensorUnit_right]
  have h1 := draws_eqToHom (n := n) (List.append_nil (α := Bool) x) h
  have h2 := h1.comp (draws_one x h1.2.1)
  rwa [mul_one] at h2

/-- The trivial braid draws the braiding of the empty word with a word. -/
theorem draws_unit_braiding (x : FT) (h : len (𝟙_ FT ⊗ x) = n) :
    Draws (1 : Braid.BraidGroup n) (β_ (𝟙_ FT) x).hom := by
  rw [braiding_tensorUnit_left]
  have h2 := (draws_one x h).comp (draws_eqToHom (List.append_nil (α := Bool) x).symm h)
  rwa [mul_one] at h2

/-- The generator of the braid group on two strands draws the braidings of the letters. -/
theorem draws_braiding_letters (a b : Bool) :
    Draws (Braid.BraidGroup.σ (n := 2) 0) (β_ (of [a]) (of [b])).hom := by
  refine ⟨rfl, rfl, ?_⟩
  rw [braidAction_σ]
  refine WordHom.ext_of_eq (congrArg (Sigma.mk [b, a]) ?_)
  show 𝟙 (of [a, b]) ≫ ((β_ (of [a]) (of [b])).hom ▷ of [] : of [a, b] ⟶ of [b, a]) = _
  refine (Category.id_comp _).trans ?_
  exact (MonoidalCategory.whiskerRight_id (β_ (of [a]) (of [b])).hom).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- A word that is not empty is a letter followed by a word. -/
theorem exists_eq_letter_tensor {q : ℕ} : ∀ {y : FT}, len y = q + 1 →
    ∃ (b : Bool) (z : FT), y = of [b] ⊗ z ∧ len z = q
  | b :: z, h => ⟨b, z, rfl, Nat.succ.inj h⟩

/-- There is one braid on `1 + q` strands that draws the braidings of the letters with the words of
`q` letters. -/
theorem exists_draws_braiding_letter : ∀ q : ℕ, ∃ c : Braid.BraidGroup (1 + q),
    ∀ (a : Bool) (y : FT), len y = q → Draws c (β_ (of [a]) y).hom
  | 0 => ⟨1, fun a y hy => by
      obtain rfl : y = 𝟙_ FT := List.eq_nil_of_length_eq_zero hy
      exact draws_braiding_unit _ rfl⟩
  | q + 1 => by
    obtain ⟨c, hc⟩ := exists_draws_braiding_letter q
    refine ⟨((1 * Braid.BraidGroup.shiftHom 1 (by omega) c) * 1) *
      Braid.BraidGroup.shiftHom 0 (n := 2) (by omega) (Braid.BraidGroup.σ 0) * 1, fun a y hy => ?_⟩
    obtain ⟨b, z, rfl, hz⟩ := exists_eq_letter_tensor hy
    rw [BraidedCategory.braiding_tensor_right_hom]
    refine (draws_associator_inv _ _ _ ?_).comp
      (((draws_braiding_letters a b).whiskerRight z _ ?_).comp
        ((draws_associator_hom _ _ _ ?_).comp
          (((hc a z hz).whiskerLeft (of [b]) _ ?_).comp (draws_associator_inv _ _ _ ?_))))
    all_goals simp only [len_tensor, hz, len_singleton] <;> omega

/-- There is one braid on `p + q` strands that draws the braidings of the words of `p` letters with
the words of `q` letters. -/
theorem exists_draws_braiding (q : ℕ) : ∀ p : ℕ, ∃ c : Braid.BraidGroup (p + q),
    ∀ x y : FT, len x = p → len y = q → Draws c (β_ x y).hom
  | 0 => ⟨1, fun x y hx hy => by
      obtain rfl : x = 𝟙_ FT := List.eq_nil_of_length_eq_zero hx
      exact draws_unit_braiding _ (by rw [len_tensor, hy, len_unit])⟩
  | p + 1 => by
    obtain ⟨c, hc⟩ := exists_draws_braiding q p
    obtain ⟨d, hd⟩ := exists_draws_braiding_letter q
    refine ⟨((1 * Braid.BraidGroup.shiftHom 0 (by omega) d) * 1) *
      Braid.BraidGroup.shiftHom 1 (by omega) c * 1, fun x y hx hy => ?_⟩
    obtain ⟨b, z, rfl, hz⟩ := exists_eq_letter_tensor hx
    rw [BraidedCategory.braiding_tensor_left_hom]
    refine (draws_associator_hom _ _ _ ?_).comp
      (((hc z y hz hy).whiskerLeft (of [b]) _ ?_).comp
        ((draws_associator_inv _ _ _ ?_).comp
          (((hd b y hy).whiskerRight z _ ?_).comp (draws_associator_hom _ _ _ ?_))))
    all_goals
      simp only [len_tensor, hz, hy, len_singleton]
      omega

/-- A braid that draws an endomorphism of every word is pure. -/
theorem mem_pureBraidGroup_of_draws {β : Braid.BraidGroup n}
    (h : ∀ v : FT, len v = n → ∃ f : v ⟶ v, Draws β f) : β ∈ Braid.PureBraidGroup n := by
  rw [Braid.PureBraidGroup.mem_iff, ← inv_eq_one]
  refine Equiv.ext fun j => ?_
  let v : FT := of (List.ofFn fun i : Fin n => decide (i = j))
  have hv : len v = n := List.length_ofFn
  obtain ⟨f, _, hw, hf⟩ := h v hv
  have h1 := getElem?_braidAction β ⟨⟨v, hv⟩, 𝟙 v⟩ j
  rw [hf] at h1
  change (List.ofFn fun i : Fin n => decide (i = j))[j.val]? =
    (List.ofFn fun i : Fin n => decide (i = j))[((Braid.BraidGroup.toPerm n β)⁻¹ j).val]? at h1
  simpa using h1

/-- There is one pure braid on `p + q` strands that draws the full twists of the words of `p`
letters with the words of `q` letters. -/
theorem exists_draws_braiding_comp_braiding (p q : ℕ) : ∃ δ ∈ Braid.PureBraidGroup (p + q),
    ∀ x y : FT, len x = p → len y = q → Draws δ ((β_ x y).hom ≫ (β_ y x).hom) := by
  obtain ⟨c, hc⟩ := exists_draws_braiding q p
  obtain ⟨d, hd⟩ : ∃ d : Braid.BraidGroup (p + q),
      ∀ x y : FT, len x = q → len y = p → Draws d (β_ x y).hom := by
    rw [Nat.add_comm]
    exact exists_draws_braiding p q
  have h : ∀ x y : FT, len x = p → len y = q → Draws (d * c) ((β_ x y).hom ≫ (β_ y x).hom) :=
    fun x y hx hy => (hc x y hx hy).comp (hd y x hy hx)
  refine ⟨d * c, mem_pureBraidGroup_of_draws fun v hv => ?_, h⟩
  obtain ⟨x, y, rfl, hx, hy⟩ : ∃ x y : FT, v = x ⊗ y ∧ len x = p ∧ len y = q :=
    ⟨of (List.take p v), of (List.drop p v), (List.take_append_drop p v).symm,
      List.length_take_of_le (by change p ≤ len v; omega),
      List.length_drop.trans (by change len v - p = q; omega)⟩
  exact ⟨_, h x y hx hy⟩

end TangleB.FT
