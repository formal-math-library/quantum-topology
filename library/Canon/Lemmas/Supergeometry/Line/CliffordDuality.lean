import Canon.Lemmas.Supergeometry.Fock.Nondegenerate
import Canon.Lemmas.Supergeometry.Line.FermionInsertions
import Canon.Lemmas.Supergeometry.Line.TwistDuality

/-!
# The duality of the Clifford twists

The twists of the opposite degrees `n` and `-n` are dual to each other.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

namespace Supermanifold

open LineBordism LineFamily

variable {S S' : Supermanifold.{0}} {f : Hom S' S} (n : ℤ)

namespace LineBordism

variable {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ Y₂ : LineObject S} {B' : LineBordism Y₀' Y₁'}
  {B : LineBordism Y₀ Y₁}

theorem eventually_pair_transport (B : LineBordism Y₀ Y₁) (s : S.space) :
    ∀ᶠ t in 𝓝 s, ∀ (x : B.Fock n s) (y : B.Fock (-n) s),
      (B.pieces t).pair n (B.transport n s t x) (B.transport (-n) s t y) =
        (B.pieces s).pair n x y := by
  filter_upwards [B.eventually_exists_isTransport s] with t ⟨φ, hφ⟩ x y
  rw [hφ.transport_eq n, hφ.transport_eq (-n)]
  exact Fock.Iso.pair_map (fun _ => rfl) x y

theorem Map.IsFibrewise.pair_fock {φ : Map f B' B} (h : φ.IsFibrewise) (t : S'.space)
    (x : B.Fock n (f t)) (y : B.Fock (-n) (f t)) :
    (B'.pieces t).pair n (h.fock n t x) (h.fock (-n) t y) = (B.pieces (f t)).pair n x y := by
  refine (Fock.Iso.pair_map (j := (B.pieces (f t)).copiesNeg n) (f := ((h.pieces t).copies n).iso)
    (f' := ((h.pieces t).copies (-n)).iso) (fun _ => rfl) _ _).symm.trans ?_
  exact congrArg₂ (fun x y => (B.pieces (f t)).pair n x y) (Fock.Iso.map_symm_map _ x)
    (Fock.Iso.map_symm_map _ y)

theorem IsGluing.pair_fock {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
    {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core}
    (g : IsGluing g₁ g₂) (s : S.space) (x₂ : B₂.Fock n s) {y₂ : B₂.Fock (-n) s}
    {x₁ : B₁.Fock n s} (y₁ : B₁.Fock (-n) s) {v : Y₁.refl.Fock (-n) s} {p q : ℕ}
    (hx : Fock.Pieces.parity _ x₁ = (-1 : ℤ) ^ p • x₁)
    (hy : Fock.Pieces.parity _ y₂ = (-1 : ℤ) ^ q • y₂)
    (hv : ∀ u, (Y₁.refl.pieces s).pair n u v =
      (B₁.pieces s).pair n (B₁.isGluing_reflRight.fock n s u x₁) y₁) :
    (B.pieces s).pair n (g.fock n s x₂ x₁) (g.fock (-n) s y₂ y₁) =
      (-1) ^ (p * q) * (B₂.pieces s).pair n x₂ (B₂.isGluing_reflLeft.fock (-n) s y₂ v) := by
  refine (g.pieces s).pair_glue (B₂.isGluing_reflLeft.pieces s) (B₁.isGluing_reflRight.pieces s)
    (B₂.reflLeft_pieces s) (B₁.reflRight_pieces s) (fun x => ?_) LineObject.points_ne_neg n x₂ y₁ hx
    hy hv
  have e := (Germ.comp_assoc _ _ (.ofSubset (core_refl Y₁).subset)).symm.trans
    ((congrArg (Germ.comp · _) g.2.1.2.2).trans (Germ.comp_assoc _ _ _))
  exact (spinMap_spinMap g.1.1 B₁.isGluing_reflRight.1.2 s x).trans ((spinMap_congr _ _ e s x).trans
    (spinMap_spinMap g.1.2 B₂.isGluing_reflLeft.1.1 s x).symm)

theorem Map.IsUnion.pair_fock {Z₀ Z₁ W₀ W₁ : LineObject S} {C : LineBordism Z₀ Z₁}
    {D : LineBordism W₀ W₁} {φ : Map (.id S) B D} {ψ : Map (.id S) C D} (w : φ.IsUnion ψ)
    (s : S.space) (x : B.Fock n s) {y : B.Fock (-n) s} {x' : C.Fock n s} (y' : C.Fock (-n) s)
    {p q : ℕ} (hx : Fock.Pieces.parity _ x' = (-1 : ℤ) ^ p • x')
    (hy : Fock.Pieces.parity _ y = (-1 : ℤ) ^ q • y) :
    (D.pieces s).pair n (w.fock n s x x') (w.fock (-n) s y y') =
      (-1) ^ (p * q) * ((B.pieces s).pair n x y * (C.pieces s).pair n x' y') := by
  refine (Fock.Iso.pair_map ?_ _ _).trans
    (Fock.Iso.pair_mul ((B.pieces s).copiesNeg n) ((C.pieces s).copiesNeg n) x y' hx hy)
  rintro (x | x) <;> rfl

theorem existsUnique_pair_fock (B : LineBordism Y₀ Y₁) (s : S.space)
    (b : Y₁.refl.Fock n s →ₗ[ℝ] Y₀.refl.Fock (-n) s →ₗ[ℝ] ℝ) : ∃! z, ∀ u w,
      TensorProduct.lift (((B.pieces s).pair n).compl₁₂ (B.isGluing_reflRight.fock n s u)
        ((B.isGluing_reflLeft.fock (-n) s).flip w)) z = b u w := by
  refine ((B.isGluing_reflRight.pieces s).copies n).existsUnique_pairGlue
    ((B.isGluing_reflLeft.pieces s).copies (-n)) ((B.pieces s).copiesNeg n)
    (fun p => rfl) (Fock.bijective_cast _ _).2 (fun q => rfl) (Fock.bijective_cast _ _).2
    ?_ ?_ b
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) (B.reflRight_pieces s x)
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) (B.reflLeft_pieces s x)

end LineBordism

/-- The Clifford twists of opposite degrees are dual to each other. -/
def flatCliffordDuality : (flatCliffordTwist n).Duality (flatCliffordTwist (-n)) where
  pair B s := (B.pieces s).pair n
  pair_parity _ _ := Fock.Iso.pair_parity _
  pair_transport := eventually_pair_transport n
  pair_map _ h := h.pair_fock n
  existsUnique_pair _ _ := Fock.Iso.existsUnique_pair _
  pair_glue g s x₂ _ _ y₁ _ _ _ hx hy hv := g.pair_fock n s x₂ y₁ hx hy hv
  pair_union w s x _ _ y' _ _ hx hy := w.pair_fock n s x y' hx hy
  existsUnique_pair_glue := existsUnique_pair_fock n

end Supermanifold

end
