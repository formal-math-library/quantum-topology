import Canon.Lemmas.Supergeometry.Fock.Adjoint
import Canon.Lemmas.Supergeometry.Fock.Irreducible
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Products with the algebras at both ends

The Fock spaces of a bordism for opposite degrees are dual to each other. If they are multiplied
with the Fock spaces of the identities, the pairing becomes a perfect pairing of the tensor product
of the former with that of the latter.
-/

open Module Function
open scoped TensorProduct

noncomputable section

universe u

namespace Fock

open Pieces

attribute [local instance] sumNeg

namespace Pieces

theorem nontrivial (A : Pieces.{u}) : Nontrivial A.Space := by
  obtain ⟨k, ξ, b, hb⟩ := A.exists_basis_vanishing
  exact ⟨_, 0, vacuum_ne_zero hb⟩

/-- A family of forms on the product of two Fock spaces that is preserved by the ends separates the
elements of the product. -/
theorem eq_zero_of_act {A A' : Pieces.{u}} {ι : Type*} {F : ι → A.Space →ₗ[ℝ] A'.Space →ₗ[ℝ] ℝ}
    (h : ∀ e i, ∃ (c : ℝ) (j : ι), ∀ x y, F i (A.isEnds.act (.of e) x) y = c * F j x y)
    (h' : ∀ e i, ∃ (c : ℝ) (j : ι), ∀ x y,
      F i (A.parity x) (A'.isEnds.act (.of e) y) = c * F j x y) (h₀ : ∃ i x y, F i x y ≠ 0)
    {z : A.Space ⊗[ℝ] A'.Space} (hz : ∀ i, TensorProduct.lift (F i) z = 0) : z = 0 := by
  have hs := isSum A A'
  choose E hE _ using fun i => hs.existsUnique_mul (F i)
  let N : Submodule ℝ (A.sum A').Space := ⨅ i, LinearMap.ker (E i)
  have hN {m} : m ∈ N ↔ ∀ i, E i m = 0 := Submodule.mem_iInf _
  by_contra hz'
  have hN' : N ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨TensorProduct.lift hs.mul z, hN.2 fun i =>
    (LinearMap.congr_fun (TensorProduct.ext' fun x y => hE i x y :
      E i ∘ₗ TensorProduct.lift hs.mul = TensorProduct.lift (F i)) z).trans (hz i),
    fun e => hz' (hs.bijective_lift_mul.1 (e.trans (map_zero _).symm))⟩
  have hE' {e i j} {c : ℝ} (h : ∀ x y, E i ((A.sum A').isEnds.act (.of e) (hs.mul x y)) =
      c * F j x y) {m} (hm : m ∈ N) : E i ((A.sum A').isEnds.act (.of e) m) = 0 :=
    (LinearMap.congr_fun (hs.hom_ext (f := E i ∘ₗ (A.sum A').isEnds.act (.of e)) (g := c • E j)
      fun x y => (h x y).trans (congrArg _ (hE j x y).symm)) m).trans
        (mul_eq_zero_of_right c (hN.1 hm j))
  have key : N = ⊤ := eq_top_of_act hN' fun e m hm => hN.2 fun i => by
    rcases e with e | e
    · obtain ⟨c, j, hj⟩ := h e i
      exact hE' (fun x y => (congrArg (E i) (act_inl_mul e x y)).trans ((hE i _ _).trans (hj x y)))
        hm
    · obtain ⟨c, j, hj⟩ := h' e i
      exact hE' (fun x y => (congrArg (E i) (act_inr_mul e x y)).trans ((hE i _ _).trans (hj x y)))
        hm
  obtain ⟨i, x, y, hi⟩ := h₀
  exact hi ((hE i x y).symm.trans (hN.1 (Submodule.eq_top_iff'.1 key _) i))

end Pieces

namespace Bordism.IsGluing

variable {P Q P' Q' : Points.{u}} {B : Bordism P Q} {B' : Bordism P' Q'} {I : Bordism Q Q}
  {J : Bordism P' P'} {l₁ : I.Piece → B.Piece} {r₁ : B.Piece → B.Piece} {l₂ : B'.Piece → B'.Piece}
  {r₂ : J.Piece → B'.Piece}

/-- The pairing of the products with elements of the Fock spaces of the identities. -/
def pairGlue (h₁ : IsGluing I B B l₁ r₁) (h₂ : IsGluing B' J B' l₂ r₂)
    (i : Iso B'.pieces B.pieces.opposite) (x : B.Space) (y : B'.Space) :
    I.Space →ₗ[ℝ] J.Space →ₗ[ℝ] ℝ :=
  i.pair.compl₁₂ (h₁.glue.flip x) (h₂.glue y)

variable (h₁ : IsGluing I B B l₁ r₁) (h₂ : IsGluing B' J B' l₂ r₂)
  (i : Iso B'.pieces B.pieces.opposite) (x : B.Space) (y : B'.Space) (u : I.Space) (w : J.Space)

theorem pairGlue_apply : h₁.pairGlue h₂ i x y u w = i.pair (h₁.glue u x) (h₂.glue y w) := rfl

theorem pairGlue_parity : h₁.pairGlue h₂ i (B.pieces.parity x) (B'.pieces.parity y)
    (I.pieces.parity u) (J.pieces.parity w) = h₁.pairGlue h₂ i x y u w := by
  rw [pairGlue_apply, ← parity_glue, ← parity_glue, Iso.pair_parity]
  rfl

theorem pairGlue_actTarget (q : Q.Point) : h₁.pairGlue h₂ i (B.actTarget q x) y u w =
    h₁.pairGlue h₂ i x y (I.actSource q (I.pieces.parity u)) w := by
  rw [pairGlue_apply, pairGlue_apply, h₁.glue_act, Space.parity_parity]

theorem pairGlue_actSource (p : P'.Point) : h₁.pairGlue h₂ i x (B'.actSource p y) u w =
    h₁.pairGlue h₂ i x (B'.pieces.parity y) u (J.actTarget p w) := by
  rw [pairGlue_apply, pairGlue_apply, h₂.glue_act]

theorem pairGlue_source {p : P.Point} {p' : P'.Point} (hp : i.onEnd (.inl p') = .inl p) :
    h₁.pairGlue h₂ i (B.actSource p x) y (I.pieces.parity u) w =
      -B.pieces.sign (.inl p) * h₁.pairGlue h₂ i x y u (J.actSource p' (J.pieces.parity w)) := by
  have h := i.pair_act (.inl p') (h₁.glue u x) (h₂.glue y w)
  have h' := h₂.glue_actSource p' (B'.pieces.parity y) (J.pieces.parity w)
  rw [Space.parity_parity] at h'
  rw [hp, parity_glue] at h
  rw [pairGlue_apply, pairGlue_apply, h₁.glue_actSource, neg_mul, h']
  exact h

theorem pairGlue_target {q : Q.Point} {q' : Q'.Point} (hq : i.onEnd (.inr q') = .inr q) :
    h₁.pairGlue h₂ i x y (I.actTarget q u) w =
      -B.pieces.sign (.inr q) * h₁.pairGlue h₂ i x (B'.actTarget q' (B'.pieces.parity y)) u
        (J.pieces.parity w) := by
  have h := i.pair_act (.inr q') (h₁.glue u x) (h₂.glue y w)
  rw [hq, parity_glue] at h
  rw [pairGlue_apply, pairGlue_apply, h₁.glue_actTarget, h₂.glue_actTarget, neg_mul]
  exact h

theorem exists_pairGlue_ne_zero (hr : ∀ x, r₁ x = x) (hl : ∀ x, l₂ x = x) :
    ∃ x y u w, h₁.pairGlue h₂ i x y u w ≠ 0 := by
  have := B.pieces.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : B.Space)
  by_contra! h
  refine hx (i.eq_of_pair fun y => ?_)
  have := h x y (I.pieces.toSpace 1) (J.pieces.toSpace 1)
  rw [pairGlue_apply, h₁.one_glue hr, h₂.glue_one hl] at this
  rw [map_zero, LinearMap.zero_apply, this]

theorem sign_mul_eq {e : B.pieces.End} {a b : ℝ} (h : a = -B.pieces.sign e * b) :
    b = -B.pieces.sign e * a := by
  rw [h, ← mul_assoc, neg_mul_neg, B.pieces.isEnds.sign_mul_self, one_mul]

variable {f : P'.Point → P.Point} {g : Q'.Point → Q.Point}
  (hf : ∀ p, i.onEnd (.inl p) = .inl (f p)) (hf' : Surjective f)
  (hg : ∀ q, i.onEnd (.inr q) = .inr (g q)) (hg' : Surjective g) (hr : ∀ x, r₁ x = x)
  (hl : ∀ x, l₂ x = x)

include hf hg hr hl

include hf' in
theorem eq_zero_of_pairGlue {z : B.Space ⊗[ℝ] B'.Space} (hz : ∀ u w,
    TensorProduct.lift (i.pair.compl₁₂ (h₁.glue u) (h₂.glue.flip w)) z = 0) : z = 0 := by
  refine eq_zero_of_act (ι := I.Space × J.Space)
    (F := fun a => i.pair.compl₁₂ (h₁.glue a.1) (h₂.glue.flip a.2)) ?_ ?_ ?_ fun a => hz a.1 a.2
  · rintro (p | q) ⟨u, w⟩
    · obtain ⟨p, rfl⟩ := hf' p
      refine ⟨-B.pieces.sign (.inl (f p)), (I.pieces.parity u, J.actSource p (J.pieces.parity w)),
        fun x y => ?_⟩
      have := h₁.pairGlue_source h₂ i x y (I.pieces.parity u) w (hf p)
      rw [Space.parity_parity] at this
      exact this
    · exact ⟨1, (I.actSource q (I.pieces.parity u), w), fun x y =>
        (h₁.pairGlue_actTarget h₂ i x y u w q).trans (one_mul _).symm⟩
  · rintro (p | q) ⟨u, w⟩
    · refine ⟨1, (I.pieces.parity u, J.pieces.parity (J.actTarget p w)), fun x y => ?_⟩
      have := h₁.pairGlue_parity h₂ i x y (I.pieces.parity u) (J.pieces.parity (J.actTarget p w))
      rw [Space.parity_parity, Space.parity_parity] at this
      exact (h₁.pairGlue_actSource h₂ i _ y u w p).trans (this.trans (one_mul _).symm)
    · refine ⟨-B.pieces.sign (.inr (g q)), (I.pieces.parity (I.actTarget (g q) u), w),
        fun x y => ?_⟩
      have := h₁.pairGlue_target h₂ i (B.pieces.parity x) (B'.pieces.parity y) u
        (J.pieces.parity w) (hg q)
      rw [Space.parity_parity, Space.parity_parity] at this
      refine (sign_mul_eq this).trans (congrArg (-B.pieces.sign _ * ·) ?_)
      have := h₁.pairGlue_parity h₂ i x y (I.pieces.parity (I.actTarget (g q) u)) w
      rw [Space.parity_parity] at this
      exact this
  · obtain ⟨x, y, u, w, h⟩ := h₁.exists_pairGlue_ne_zero h₂ i hr hl
    exact ⟨(u, w), x, y, h⟩

include hg' in
theorem eq_zero_of_pairGlue' {z : J.Space ⊗[ℝ] I.Space} (hz : ∀ x y,
    TensorProduct.lift (h₁.pairGlue h₂ i x y).flip z = 0) : z = 0 := by
  refine eq_zero_of_act (A := J.pieces) (A' := I.pieces) (ι := B.Space × B'.Space)
    (F := fun a => (h₁.pairGlue h₂ i a.1 a.2).flip) ?_ ?_ ?_ fun a => hz a.1 a.2
  · rintro (p | p) ⟨x, y⟩
    · refine ⟨-B.pieces.sign (.inl (f p)), (B.pieces.parity (B.actSource (f p) x),
        B'.pieces.parity y), fun w u => ?_⟩
      have := h₁.pairGlue_source h₂ i x y u (J.pieces.parity w) (hf p)
      rw [Space.parity_parity] at this
      refine (sign_mul_eq this).trans (congrArg (-B.pieces.sign _ * ·) ?_)
      have := h₁.pairGlue_parity h₂ i (B.pieces.parity (B.actSource (f p) x)) (B'.pieces.parity y)
        u w
      rw [Space.parity_parity, Space.parity_parity] at this
      exact this
    · refine ⟨1, (x, B'.actSource p (B'.pieces.parity y)), fun w u => ?_⟩
      have := h₁.pairGlue_actSource h₂ i x (B'.pieces.parity y) u w p
      rw [Space.parity_parity] at this
      exact this.symm.trans (one_mul _).symm
  · rintro (q | q) ⟨x, y⟩
    · refine ⟨1, (B.pieces.parity (B.actTarget q x), B'.pieces.parity y), fun w u => ?_⟩
      have h := h₁.pairGlue_actTarget h₂ i x y (I.pieces.parity u) (J.pieces.parity w) q
      have := h₁.pairGlue_parity h₂ i (B.pieces.parity (B.actTarget q x)) (B'.pieces.parity y) u w
      rw [Space.parity_parity] at h
      rw [Space.parity_parity, Space.parity_parity] at this
      exact h.symm.trans (this.trans (one_mul _).symm)
    · obtain ⟨q, rfl⟩ := hg' q
      refine ⟨-B.pieces.sign (.inr (g q)), (x, B'.actTarget q (B'.pieces.parity y)),
        fun w u => ?_⟩
      have := h₁.pairGlue_target h₂ i x y u (J.pieces.parity w) (hg q)
      rw [Space.parity_parity] at this
      exact this
  · obtain ⟨x, y, u, w, h⟩ := h₁.exists_pairGlue_ne_zero h₂ i hr hl
    exact ⟨(x, y), w, u, h⟩

include hf' hg' in
/-- The pairings of the products with elements of the Fock spaces of the identities are perfect. -/
theorem existsUnique_pairGlue (b : I.Space →ₗ[ℝ] J.Space →ₗ[ℝ] ℝ) :
    ∃! z : B.Space ⊗[ℝ] B'.Space, ∀ u w,
      TensorProduct.lift (i.pair.compl₁₂ (h₁.glue u) (h₂.glue.flip w)) z = b u w := by
  let D := (TensorProduct.map₂ h₁.glue h₂.glue.flip).compr₂ (TensorProduct.lift i.pair)
  have hD (u w z) : D (u ⊗ₜ w) z =
      TensorProduct.lift (i.pair.compl₁₂ (h₁.glue u) (h₂.glue.flip w)) z :=
    LinearMap.congr_fun (TensorProduct.ext' fun x y => rfl : D (u ⊗ₜ w) =
      TensorProduct.lift (i.pair.compl₁₂ (h₁.glue u) (h₂.glue.flip w))) z
  have : D.IsPerfPair := .of_injective ((injective_iff_map_eq_zero D).2 fun t ht => ?_)
    ((injective_iff_map_eq_zero D.flip).2 fun z hz => h₁.eq_zero_of_pairGlue h₂ i hf hf' hg hr hl
      fun u w => (hD u w z).symm.trans (LinearMap.congr_fun hz _))
  · obtain ⟨z, hz, hz'⟩ := (LinearMap.IsPerfPair.bijective_right D).existsUnique
      (TensorProduct.lift b)
    refine ⟨z, fun u w => (hD u w z).symm.trans (LinearMap.congr_fun hz _), fun z' h => hz' z' ?_⟩
    exact TensorProduct.ext' fun u w => (hD u w z').trans (h u w)
  · refine (TensorProduct.comm ℝ _ _).injective ((h₁.eq_zero_of_pairGlue' h₂ i hf hg hg' hr hl
      fun x y => ?_).trans (map_zero _).symm)
    refine Eq.trans ?_ (LinearMap.congr_fun ht (x ⊗ₜ y))
    exact LinearMap.congr_fun (TensorProduct.ext' fun u w => rfl :
      TensorProduct.lift (h₁.pairGlue h₂ i x y).flip ∘ₗ (TensorProduct.comm ℝ _ _).toLinearMap =
        D.flip (x ⊗ₜ y)) t

end Bordism.IsGluing

end Fock

end
