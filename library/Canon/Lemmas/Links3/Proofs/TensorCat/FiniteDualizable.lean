import Canon.Lemmas.Links3.Proofs.TensorCat.FiniteAdjunctions
import Canon.Lemmas.Links3.Proofs.TensorCat.FiniteDuality

/-!
# Dualizable finite tensor categories

The chains of adjunctions, the zigzag identity and the dualizability conditions of the proofs on the
3-category of finite tensor categories are the official ones.

## Main results

* `Published3.Links.FiniteDualizable.hasAdjointChain_toOther_iff`,
  `Published3.Links.FiniteDualizable.hasFullAdjointChain_toOther_iff`: chains of adjunctions.
* `Published3.Links.FiniteDualizable.satisfiesZigzag_iff`: the zigzag identity.
* `Published3.Links.FiniteDualizable.nonempty_twoDualizability_iff`,
  `Published3.Links.FiniteDualizable.isTwoDualizable_iff`: 2-dualizability.
* `Published3.Links.FiniteDualizable.nonempty_fullDualizability_iff`: full dualizability.
-/

open CategoryTheory TensorCat MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxRightLinear Functor.OplaxRightLinear

noncomputable section

universe w

namespace Published3.Links.FiniteDualizable

open BimoduleFunctors (functorEquiv)

open FiniteAdjunctions (adjunctionEquiv)

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k}

/-- **Infinite chains of adjunctions of bimodule functors** are the official ones. -/
theorem hasAdjointChain_functorEquiv_iff {M N : FinBimodCat k A B} (f : M ⟶ N) :
    (functorEquiv f).HasAdjointChain ↔ FinBimodCat.HasAdjointChain f :=
  ⟨fun ⟨R, L, h₀, h⟩ => ⟨fun n => functorEquiv.symm (R n), fun n => functorEquiv.symm (L n),
      functorEquiv.symm_apply_eq.2 h₀,
      fun n => ⟨(h n).1.map (BimoduleAdjunctions.adjunctionEquiv _ _).symm,
        (h n).2.map (BimoduleAdjunctions.adjunctionEquiv _ _).symm⟩⟩,
    fun ⟨F, G, h₀, h⟩ => ⟨fun n => functorEquiv (F n), fun n => functorEquiv (G n),
      congrArg functorEquiv h₀, fun n => ⟨(h n).1.map (BimoduleAdjunctions.adjunctionEquiv _ _),
        (h n).2.map (BimoduleAdjunctions.adjunctionEquiv _ _)⟩⟩⟩

/-- **Infinite chains of adjunctions of bimodule categories** are the official ones. -/
theorem hasAdjointChain_toOther_iff (M : FinBimodCat k A B) :
    Canon.FiniteBimoduleCat.HasAdjointChain (A := A.toOther) (B := B.toOther) M.toOther ↔
      Nonempty (FinBimodCat.AdjunctionChain M) :=
  ⟨fun ⟨R, L, h₀, h⟩ =>
    ⟨{  forward := fun n => FinBimodCat.ofOther (R n)
        backward := fun n => FinBimodCat.ofOther (L n)
        forward_zero := congrArg FinBimodCat.ofOther h₀
        adjunction := fun n => (adjunctionEquiv _ _).symm (h n).1.some
        adjunction' := fun n => (adjunctionEquiv _ _).symm (h n).2.some }⟩,
    fun ⟨c⟩ => ⟨fun n => (c.forward n).toOther, fun n => (c.backward n).toOther,
      congrArg FinBimodCat.toOther c.forward_zero,
      fun n => ⟨⟨adjunctionEquiv _ _ (c.adjunction n)⟩, ⟨adjunctionEquiv _ _ (c.adjunction' n)⟩⟩⟩⟩

/-- **Chains of adjunctions with chains through all units and counits** are the official ones. -/
theorem hasFullAdjointChain_toOther_iff (M : FinBimodCat k A B) :
    Canon.FiniteBimoduleCat.HasFullAdjointChain (A := A.toOther) (B := B.toOther) M.toOther ↔
      ∃ c : FinBimodCat.AdjunctionChain M, ∀ n : ℤ,
        FinTensorCat.FullDualizability.HasAdjointChains (c.adjunction n) ∧
          FinTensorCat.FullDualizability.HasAdjointChains (c.adjunction' n) := by
  constructor
  · rintro ⟨R, L, a, b, h₀, h⟩
    refine ⟨{ forward := fun n => FinBimodCat.ofOther (R n)
              backward := fun n => FinBimodCat.ofOther (L n)
              forward_zero := congrArg FinBimodCat.ofOther h₀
              adjunction := fun n => (adjunctionEquiv _ _).symm (a n)
              adjunction' := fun n => (adjunctionEquiv _ _).symm (b n) }, fun n => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h n
    exact ⟨⟨(hasAdjointChain_functorEquiv_iff _).1 h₁, (hasAdjointChain_functorEquiv_iff _).1 h₂⟩,
      (hasAdjointChain_functorEquiv_iff _).1 h₃, (hasAdjointChain_functorEquiv_iff _).1 h₄⟩
  · rintro ⟨c, h⟩
    refine ⟨fun n => (c.forward n).toOther, fun n => (c.backward n).toOther,
      fun n => adjunctionEquiv _ _ (c.adjunction n), fun n => adjunctionEquiv _ _ (c.adjunction' n),
      congrArg FinBimodCat.toOther c.forward_zero, fun n => ?_⟩
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h n
    exact ⟨(hasAdjointChain_functorEquiv_iff _).2 h₁, (hasAdjointChain_functorEquiv_iff _).2 h₂,
      (hasAdjointChain_functorEquiv_iff _).2 h₃, (hasAdjointChain_functorEquiv_iff _).2 h₄⟩

/-- **2-dualizability**: the official structures consist of a duality whose evaluation and
coevaluation have the chains of the proofs. -/
theorem nonempty_twoDualizability_iff (C : FinTensorCat.{w, w, w + 1} k) :
    Nonempty (FinTensorCat.TwoDualizability C) ↔
      ∃ (D : FinTensorCat k) (d : FinTensorCat.Duality C D),
        Canon.FiniteBimoduleCat.HasAdjointChain (A := d.prod.toOther)
            (B := (FinTensorCat.vect k).toOther) d.ev.toOther ∧
          Canon.FiniteBimoduleCat.HasAdjointChain (A := (FinTensorCat.vect k).toOther)
            (B := d.prod'.toOther) d.coev.toOther :=
  ⟨fun ⟨t⟩ => ⟨t.dual, t.duality, (hasAdjointChain_toOther_iff _).2 t.ev_chain,
      (hasAdjointChain_toOther_iff _).2 t.coev_chain⟩,
    fun ⟨D, d, h, h'⟩ => ⟨⟨D, d, (hasAdjointChain_toOther_iff _).1 h,
      (hasAdjointChain_toOther_iff _).1 h'⟩⟩⟩

/-- **Full dualizability**: the official structures consist of a duality whose evaluation and
coevaluation have the chains of the proofs. -/
theorem nonempty_fullDualizability_iff (C : FinTensorCat.{w, w, w + 1} k) :
    Nonempty (FinTensorCat.FullDualizability C) ↔
      ∃ (D : FinTensorCat k) (d : FinTensorCat.Duality C D),
        Canon.FiniteBimoduleCat.HasFullAdjointChain (A := d.prod.toOther)
            (B := (FinTensorCat.vect k).toOther) d.ev.toOther ∧
          Canon.FiniteBimoduleCat.HasFullAdjointChain (A := (FinTensorCat.vect k).toOther)
            (B := d.prod'.toOther) d.coev.toOther :=
  ⟨fun ⟨t⟩ => ⟨t.dual, t.duality, (hasFullAdjointChain_toOther_iff _).2 t.ev_chain,
      (hasFullAdjointChain_toOther_iff _).2 t.coev_chain⟩,
    fun ⟨D, d, h, h'⟩ => ⟨⟨D, d, (hasFullAdjointChain_toOther_iff _).1 h,
      (hasFullAdjointChain_toOther_iff _).1 h'⟩⟩⟩

/-- **The zigzag identity** of the proofs says that the identity is an official composite. -/
theorem satisfiesZigzag_iff (E : FinBimodCat k A B) (G : FinBimodCat k B A) :
    Canon.SatisfiesZigzag (A := A.toOther) (B := B.toOther) E.toOther G.toOther ↔
      Nonempty (FinBimodCat.Composite E G (FinBimodCat.regular A)) :=
  FinBimodCat.nonempty_composite_iff (M := E) (N := G) (P := FinBimodCat.regular A)

section RightLinear

variable {R : Type*} [Category* R] [MonoidalCategory R] {X : Type*} [Category* X]
  [MonoidalRightAction R X] {Y : Type*} [Category* Y] [MonoidalRightAction R Y] (T : X ⥤ Y)
  [T.OplaxRightLinear R]

/-- A functor that commutes with right actions carries comparisons compatible with tensor products
to such comparisons. -/
theorem map_comp_lineator_associator {x y z z' : X} {b b' c : R} (u : c ⟶ b ⊗ b')
    (f : z ⟶ x ⊙ᵣ c) (p : z ⟶ z') (g : z' ⟶ y ⊙ᵣ b') (h : y ⟶ x ⊙ᵣ b)
    (e : f ≫ x ⊴ᵣ u ≫ (αᵣ x b b').hom = p ≫ g ≫ h ⊵ᵣ b') :
    (T.map f ≫ δᵣ T x c) ≫ T.obj x ⊴ᵣ u ≫ (αᵣ (T.obj x) b b').hom =
      T.map p ≫ (T.map g ≫ δᵣ T y b') ≫ (T.map h ≫ δᵣ T x b) ⊵ᵣ b' := by
  have i := congrArg T.map e
  simp only [Functor.map_comp] at i
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, ← δᵣ_naturality_right_assoc,
    δᵣ_associativity, Category.assoc, ← δᵣ_naturality_left_assoc, reassoc_of% i]

/-- A functor that commutes with right actions carries comparisons compatible with units to such
comparisons. -/
theorem map_comp_lineator_unitor {x z : X} {c : R} (u : c ⟶ 𝟙_ R) (f : z ⟶ x ⊙ᵣ c) {g : z ⟶ x}
    (e : f ≫ x ⊴ᵣ u ≫ (ρᵣ x).hom = g) :
    (T.map f ≫ δᵣ T x c) ≫ T.obj x ⊴ᵣ u ≫ (ρᵣ (T.obj x)).hom = T.map g := by
  rw [Category.assoc, ← δᵣ_naturality_right_assoc, δᵣ_unitality_hom, ← e]
  simp only [Functor.map_comp]

end RightLinear

section Flip

variable {C D E : FinTensorCat.{w, w, w + 1} k}
  {box : C.toOther.carrier × D.toOther.carrierᴹᵒᵖ ⥤ E.toOther.carrier} [box.Monoidal]

/-- An equivalence of finite bimodule categories is one of categories. -/
def equivalenceOfBimodule {M N : FinBimodCat k A B} (e : Bicategory.Equivalence M N) :
    M.carrier ≌ N.carrier :=
  CategoryTheory.Equivalence.mk e.hom.toFunctor e.inv.toFunctor
    ⟨e.unit.hom.1, e.unit.inv.1, congrArg Subtype.val e.unit.hom_inv_id,
      congrArg Subtype.val e.unit.inv_hom_id⟩
    ⟨e.counit.hom.1, e.counit.inv.1, congrArg Subtype.val e.counit.hom_inv_id,
      congrArg Subtype.val e.counit.inv_hom_id⟩

/-- A module category equivalent to a flip of a bimodule category is a flip of it. -/
theorem isFlipToRight_of_equivalence {G : FinBimodCat k D C}
    {N N' : FinBimodCat k (FinTensorCat.vect k) E} (e : Bicategory.Equivalence N' N)
    (h : Canon.IsFlipToRight (C := C.toOther) (D := D.toOther) (P := E.toOther) box G.toOther
      N.toOther) :
    Canon.IsFlipToRight (C := C.toOther) (D := D.toOther) (P := E.toOther) box G.toOther
      N'.toOther := by
  obtain ⟨V, iso, h₁, h₂, h₃, h₄, h₅⟩ := h
  let T := e.inv.toFunctor
  refine ⟨V.trans (equivalenceOfBimodule e).symm,
    fun c d m => T.mapIso (iso c d m) ≪≫ (Functor.RightLinear.μᵣIso T _ _).symm,
      fun {c c'} f d m => ?_, fun c {d d'} g m => ?_, fun c d {m m'} h => ?_,
        fun c c' d d' m => ?_, fun m => ?_⟩
  · have i := congrArg T.map (h₁ f d m)
    simp only [Functor.map_comp] at i
    change T.map (V.functor.map _) ≫ T.map (iso c' d m).hom ≫ δᵣ T _ _ =
      (T.map (iso c d m).hom ≫ δᵣ T _ _) ≫ T.obj (V.functor.obj m) ⊴ᵣ box.map _
    rw [reassoc_of% i, Category.assoc, ← δᵣ_naturality_right]
  · have i := congrArg T.map (h₂ c g m)
    simp only [Functor.map_comp] at i
    change T.map (V.functor.map _) ≫ T.map (iso c d' m).hom ≫ δᵣ T _ _ =
      (T.map (iso c d m).hom ≫ δᵣ T _ _) ≫ T.obj (V.functor.obj m) ⊴ᵣ box.map _
    rw [reassoc_of% i, Category.assoc, ← δᵣ_naturality_right]
  · have i := congrArg T.map (h₃ c d h)
    simp only [Functor.map_comp] at i
    change T.map (V.functor.map _) ≫ T.map (iso c d m').hom ≫ δᵣ T _ _ =
      (T.map (iso c d m).hom ≫ δᵣ T _ _) ≫ T.map (V.functor.map h) ⊵ᵣ _
    rw [reassoc_of% i, Category.assoc, ← δᵣ_naturality_left]
  · exact map_comp_lineator_associator T _ _ _ _ _ (h₄ c c' d d' m)
  · exact map_comp_lineator_unitor T _ _ (h₅ m)

end Flip

section Duals

variable {C D : Canon.FiniteTensorCat.{w, w, w + 1} k}

/-- A finite tensor category with another choice of duals. -/
@[reducible]
def withDuals (C : Canon.FiniteTensorCat.{w, w, w + 1} k) (r : RigidCategory C.carrier) :
    Canon.FiniteTensorCat.{w, w, w + 1} k :=
  { C with rigid := r }

/-- Adjunctions of bimodule categories do not depend on the choices of duals. -/
def adjunctionWithDuals {M : Canon.FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {N : Canon.FiniteBimoduleCat.{w, w, w + 1} k D.carrier C.carrier}
    (r : RigidCategory C.carrier) (r' : RigidCategory D.carrier)
    (a : Canon.BimoduleAdjunction M N) :
    Canon.BimoduleAdjunction (C := withDuals C r) (D := withDuals D r') M N where
  unitTarget := a.unitTarget
  counitSource := a.counitSource
  unitBalanced := a.unitBalanced
  unitBalanced_isRelativeTensor := a.unitBalanced_isRelativeTensor
  counitBalanced := a.counitBalanced
  counitBalanced_isRelativeTensor := a.counitBalanced_isRelativeTensor
  unit := a.unit
  counit := a.counit
  left_triangle := a.left_triangle
  right_triangle := a.right_triangle

/-- Infinite chains of adjunctions do not depend on the choices of duals. -/
theorem hasAdjointChain_withDuals
    {M : Canon.FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier} (h : M.HasAdjointChain)
    (r : RigidCategory C.carrier) (r' : RigidCategory D.carrier) :
    Canon.FiniteBimoduleCat.HasAdjointChain (A := withDuals C r) (B := withDuals D r') M := by
  obtain ⟨R, L, h₀, h⟩ := h
  exact ⟨R, L, h₀, fun n => ⟨(h n).1.map (adjunctionWithDuals r r'),
    (h n).2.map (adjunctionWithDuals r' r)⟩⟩

end Duals

section PerfectField

variable [PerfectField k] (C : FinTensorCat.{w, w, w + 1} k)

/-- Over a perfect field the evaluation of a finite tensor category, and a bimodule category
equivalent to its coevaluation, are part of infinite chains of adjunctions. -/
theorem exists_adjunctionChain : ∃ (E : FinTensorCat.{w, w, w + 1} k)
    (P : FinTensorCat.Product C C.mop E) (coev : FinBimodCat k (FinTensorCat.vect k) E),
      Nonempty (Bicategory.Equivalence coev P.swap.coevaluation) ∧
        Nonempty (FinBimodCat.AdjunctionChain P.evaluation) ∧
          Nonempty (FinBimodCat.AdjunctionChain coev) := by
  obtain ⟨E, ⟨P⟩⟩ := FinTensorCat.exists_product C C.mop
  have hev := P.projective_evaluation_actionObj
  have hcoev := P.swap.coevaluation.projective_dualOp'_actionObj
    P.swap.projective_coevaluation_actionObj
  obtain ⟨D⟩ := P.evaluation.nonempty_dualPairing_dualOp hev
  obtain ⟨D'⟩ := P.swap.coevaluation.dualOp'.nonempty_dualPairing_dualOp hcoev
  exact ⟨E, P, P.swap.coevaluation.dualOp'.dualOp,
    P.swap.coevaluation.nonempty_equivalence_dualOp_dualOp',
    (D.nonempty_adjunctionChain hev (P.evaluation.projective_dualOp_actionObj hev)).1,
    (D'.nonempty_adjunctionChain hcoev
      (P.swap.coevaluation.dualOp'.projective_dualOp_actionObj hcoev)).2⟩

/-- **2-dualizable finite tensor categories**: over a perfect field the condition of the proofs
holds exactly when there is an official 2-dualizability structure.  Both hold for every finite
tensor category, with the same evaluation and coevaluation. -/
theorem isTwoDualizable_iff :
    Canon.IsTwoDualizable C.toOther ↔ Nonempty (FinTensorCat.TwoDualizability C) := by
  obtain ⟨E, P, coev, ⟨Ψ⟩, hev, hcoev⟩ := exists_adjunctionChain C
  obtain ⟨hz, hz'⟩ := FinTensorCat.exists_zigzag_of_equivalence_coevaluation P P.swap Ψ
  refine ⟨fun _ => ⟨⟨C.mop, ⟨E, P, E, P.swap, P.evaluation, coev, hz, hz'⟩, hev, hcoev⟩⟩,
    fun _ => ⟨{ FiniteDuality.tensorDuality P with
      coev := coev.toOther
      coevFlip := isFlipToRight_of_equivalence (box := FiniteDuality.box P) Ψ
        (FiniteDuality.isFlipToRight_coevaluation P) }, ?_, ?_⟩⟩
  · exact hasAdjointChain_withDuals ((hasAdjointChain_toOther_iff _).2 hev) E.toOther.rigid
      (Canon.FiniteTensorCat.vect k).rigid
  · exact hasAdjointChain_withDuals ((hasAdjointChain_toOther_iff _).2 hcoev)
      (Canon.FiniteTensorCat.vect k).rigid E.toOther.rigid

end PerfectField

end Published3.Links.FiniteDualizable
