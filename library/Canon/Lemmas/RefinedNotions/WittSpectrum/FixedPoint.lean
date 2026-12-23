import Canon.HigherFusion.FusionTwo.Classification.NondegenerateSpace
import Canon.Lemmas.HigherCat.Equivariant

/-!
# Homotopy fixed points of the 2-groupoid of non-degenerate braided fusion categories

Let `P` be a braided fusion category with Müger centre `sVec`, and let the parity of `sVec` extend
to a monoidal involution of `P`.  Then `P` is a homotopy fixed point of the action of `Bℤ/2` on the
2-groupoid of such categories.  On a simplex with the strings `g₀, …, gₙ` in `ℤ/2`, the cochain
`(i, j) ↦ gᵢ(i, j)` changes the identification of the Müger centre with `sVec`, and the powers of
the involution compensate its coboundary.

## Main definition

* `RefinedNotions.fixedMap`: the equivariant map from the universal space of `Bℤ/2`.
-/

universe w v u

open CategoryTheory MonoidalCategory Simplicial Opposite Bicategory BraidedEquivalenceGroupoid
open HigherCat HigherFusion SVectNondegenerate TensorCat

noncomputable section

namespace RefinedNotions

section Powers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (θ : MonoidalInvolution C)

open scoped Classical in
/-- The power of a monoidal involution by an element of `ℤ/2`. -/
def powIso (z : Parity.{w}) : 𝟭 C ≅ 𝟭 C :=
  if z = 1 then Iso.refl _ else θ.natIso

instance powIso_isMonoidal (z : Parity.{w}) : NatTrans.IsMonoidal (powIso θ z).hom := by
  unfold powIso
  split
  · exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 C)))
  · infer_instance

theorem powIso_mul (a b : Parity.{w}) (X : C) :
    (powIso θ (a * b)).hom.app X = (powIso θ a).hom.app X ≫ (powIso θ b).hom.app X := by
  have h : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by
    unfold Multiplicative; decide
  have hne : (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : Parity.{w}) ≠ 1 := fun h' =>
    absurd (congrArg ULift.down h') (by decide)
  have h1 : powIso θ (1 : Parity.{w}) = Iso.refl _ := if_pos rfl
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl
  · rw [show (ULift.up 1 : Parity.{w}) = 1 from rfl]; simp [h1]
  · rw [show (ULift.up 1 : Parity.{w}) = 1 from rfl]; simp [h1]
  · rw [show (ULift.up 1 : Parity.{w}) = 1 from rfl]; simp [h1]
  · rw [show (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : Parity.{w}) *
        ULift.up (Multiplicative.ofAdd 1) = 1 from ULift.ext _ _ (by decide), h1]
    unfold powIso
    rw [if_neg hne]
    exact (θ.toIdInvolution.square X).symm

end Powers

section Simplex

variable {k : Type u} [Field k] {P : SVectNondegenerate k} {θ : MonoidalInvolution P.carrier}
  (hθ : ∀ e, θ.toIdInvolution.app (P.embedding.obj e) =
    P.embedding.map ((parity k).toIdInvolution.app e))

include hθ in
/-- The powers agree on the image of `sVect`. -/
theorem powIso_embedding (z : Parity.{u + 1}) (e : (SuperVec k).1) :
    (powIso θ z).hom.app (P.embedding.obj e) = P.embedding.map ((parityPow k z).hom.app e) := by
  unfold powIso parityPow
  split
  · exact (P.embedding.map_id e).symm
  · exact hθ e

variable {ι : Type} [Preorder ι] (c : ∀ {i j : ι}, i ≤ j → Parity.{u + 1})

/-- The coboundary of a cochain of degree one. -/
def cobound {i j l : ι} (p : i ≤ j) (q : j ≤ l) : Parity.{u + 1} := c p * c q * c (p.trans q)

/-- Elements of `ℤ/2` are their own inverses. -/
theorem parity_mul_self (z : Parity.{w}) : z * z = 1 := by
  obtain ⟨z⟩ := z
  have : ∀ z : Multiplicative (ZMod 2), z * z = 1 := by unfold Multiplicative; decide
  exact ULift.ext _ _ (this z)

variable (P) in
theorem parityIso_isMonoidal (z : Parity.{u + 1}) : NatTrans.IsMonoidal (parityIso z P).hom := by
  dsimp only [parityIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
  infer_instance

variable (θ) in
/-- A power of the parity as a 2-morphism of the 2-groupoid of braided fusion categories. -/
def phase (z : Parity.{u + 1}) : 𝟙 P.toBraidedFusionCat ⟶ 𝟙 P.toBraidedFusionCat :=
  homMk (powIso θ z).hom (powIso_isMonoidal θ z) (inferInstanceAs (IsIso (powIso θ z).hom))

omit [Preorder ι] in
theorem cobound_cobound (a b c d e f : Parity.{w}) :
    a * b * c * (c * d * e) = b * d * f * (a * f * e) := by
  have h : a * b * c * (c * d * e) = a * b * d * e * (c * c) := by ac_rfl
  have h' : b * d * f * (a * f * e) = a * b * d * e * (f * f) := by ac_rfl
  rw [h, h', parity_mul_self, parity_mul_self]

/-- The simplex on a category `P` with a parity, given by a cochain. -/
def fixedSimplex : NondegenerateSimplex k ι where
  obj _ := P
  hom _ := 𝟙 P.toBraidedFusionCat
  iso {i j} p := Functor.rightUnitor P.embedding ≪≫ parityIso (c p) P
  iso_isMonoidal p :=
    have := parityIso_isMonoidal P (c p)
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.rightUnitor P.embedding).hom ≫
      (parityIso (c p) P).hom))
  comp p q := (Bicategory.leftUnitor (𝟙 P.toBraidedFusionCat)).hom ≫ phase θ (cobound c p q)
  comp_iso {i j l} p q e := by
    have h (p) : (Functor.rightUnitor P.embedding ≪≫ parityIso p P).hom.app e =
        P.embedding.map ((parityPow k p).hom.app e) :=
      (Category.id_comp _).trans (parityIso_app _ _ _)
    refine (congrArg₂ (· ≫ ·) ((Category.id_comp _).trans
      (powIso_embedding hθ (cobound c p q) e)) (h (c (p.trans q)))).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (h (c p)) (h (c q))).symm
    rw [← powIso_embedding hθ, ← powIso_embedding hθ, ← powIso_embedding hθ, ← powIso_embedding hθ,
      ← powIso_mul, ← powIso_mul, cobound, mul_assoc, parity_mul_self, mul_one]
  comp_assoc {i j l m} p q r := hom_ext fun X => by
    change (𝟙 _ ≫ (powIso θ (cobound c p q)).hom.app X) ≫
        𝟙 _ ≫ (powIso θ (cobound c (p.trans q) r)).hom.app X =
      𝟙 _ ≫ (𝟙 _ ≫ (powIso θ (cobound c q r)).hom.app X) ≫
        𝟙 _ ≫ (powIso θ (cobound c p (q.trans r))).hom.app X
    simp only [Category.id_comp]
    refine (powIso_mul θ _ _ X).symm.trans (Eq.trans ?_ (powIso_mul θ _ _ X))
    exact congrArg (fun z => (powIso θ z).hom.app X) (cobound_cobound _ _ _ _ _ _)

/-- The cochain of a simplex of the universal space of `Bℤ/2`. -/
def diagonalCochain {n : SimplexCategoryᵒᵖ}
    (g : (homotopyFixedPoints.universalSpace BZTwo.{u + 1}.X).obj n)
    {i j : Fin (n.unop.len + 1)} (p : i ≤ j) : Parity.{u + 1} :=
  (show ComposableArrows ParityCat.{u + 1} n.unop.len from g i).map (homOfLE p)

/-- The homotopy fixed point of `BMF1C^ndeg(sVect)` that a parity gives. -/
def fixedMap : homotopyFixedPoints.universalSpace BZTwo.{u + 1}.X ⟶ (nondegenerateSpace k).X where
  app n := ↾fun g => fixedSimplex hθ (diagonalCochain g)
  naturality n m φ := by
    ext g
    rfl

/-- It is equivariant. -/
theorem fixedMap_smul {n : SimplexCategoryᵒᵖ} (z : BZTwo.{u + 1}.X.obj n)
    (g : (homotopyFixedPoints.universalSpace BZTwo.{u + 1}.X).obj n) :
    (fixedMap hθ).app n (smulApp BZTwo.X _ z g) =
      smulApp BZTwo.X (nondegenerateSpace k).X z ((fixedMap hθ).app n g) := by
  have hz {i j : Fin (n.unop.len + 1)} (p : i ≤ j) :
      diagonalCochain (smulApp BZTwo.X _ z g) p =
        @id Parity.{u + 1}
          ((show ComposableArrows ParityCat.{u + 1} n.unop.len from z).map (homOfLE p)) *
          diagonalCochain g p := rfl
  refine NondegenerateSimplex.ext' rfl (fun _ => HEq.rfl) (fun p => heq_of_eq ?_)
    fun p q => heq_of_eq ?_
  · ext e
    refine ((Category.id_comp _).trans (parityIso_app _ P e)).trans (Eq.trans ?_
      (NondegenerateSimplex.smulIso_app z (fixedSimplex hθ (diagonalCochain g)) p e).symm)
    refine Eq.trans ?_ (congrArg (· ≫ _) ((Category.id_comp _).trans (parityIso_app _ P e))).symm
    have h (a b : Parity.{u + 1}) : P.embedding.map ((parityPow k (a * b)).hom.app e) =
        P.embedding.map ((parityPow k b).hom.app e) ≫
          P.embedding.map ((parityPow k a).hom.app e) := by
      rw [mul_comm, parityPow_mul]
      exact P.embedding.map_comp _ _
    exact (congrArg (fun w => P.embedding.map ((parityPow k w).hom.app e)) (hz p)).trans (h _ _)
  · refine congrArg (fun w => (Bicategory.leftUnitor (𝟙 P.toBraidedFusionCat)).hom ≫ phase θ w) ?_
    have h3 : @id Parity.{u + 1}
        ((show ComposableArrows ParityCat.{u + 1} n.unop.len from z).map (homOfLE (p.trans q))) =
        @id Parity.{u + 1}
          ((show ComposableArrows ParityCat.{u + 1} n.unop.len from z).map (homOfLE q)) *
        @id Parity.{u + 1}
          ((show ComposableArrows ParityCat.{u + 1} n.unop.len from z).map (homOfLE p)) :=
      (congrArg (show ComposableArrows ParityCat.{u + 1} n.unop.len from z).map
        (Subsingleton.elim _ _)).trans (Functor.map_comp _ (homOfLE p) (homOfLE q))
    have h4 (a b x y w : Parity.{u + 1}) : a * x * (b * y) * (b * a * w) = x * y * w := by
      have h : a * x * (b * y) * (b * a * w) = (a * a) * (b * b) * (x * y * w) := by ac_rfl
      rw [h, parity_mul_self, parity_mul_self, one_mul, one_mul]
    exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hz p) (hz q))
      ((hz (p.trans q)).trans (congrArg (· * _) h3))).trans (h4 _ _ _ _ _)

/-- The vertex of the homotopy fixed point is the category. -/
theorem fixedMap_one : (fixedMap hθ).app (op ⦋0⦌) (fun _ => oneApp BZTwo.X _) =
    NondegenerateSimplex.ofString (ComposableArrows.mk₀ P) := by
  refine NondegenerateSimplex.ext' rfl (fun {i j} p => ?_) (fun {i j} p => ?_)
    (fun {i j l} p q => ?_)
  · exact HEq.rfl
  · refine heq_of_eq (Iso.ext (NatTrans.ext (funext fun e => ?_)))
    refine ((Category.id_comp _).trans (parityIso_app _ P e)).trans ?_
    have h : diagonalCochain (fun _ => oneApp BZTwo.{u + 1}.X (op ⦋0⦌)) p = 1 := rfl
    refine (congrArg (fun w => P.embedding.map ((parityPow k w).hom.app e)) h).trans ?_
    rw [parityPow_one]
    exact P.embedding.map_id e
  · refine heq_of_eq (hom_ext fun X => ?_)
    refine Eq.trans ?_ (natTrans_eqToHom (congrArg Hom.toEquivalence
      ((ComposableArrows.mk₀ P).map_comp (homOfLE p) (homOfLE q))).symm X).symm
    have h : cobound (diagonalCochain (fun _ => oneApp BZTwo.{u + 1}.X (op ⦋0⦌))) p q = 1 := rfl
    refine (Category.id_comp _).trans ((congrArg (fun w => (powIso θ w).hom.app X) h).trans ?_)
    have h1 : powIso θ (1 : Parity.{u + 1}) = Iso.refl _ := if_pos rfl
    rw [h1]
    rfl

end Simplex

end RefinedNotions
