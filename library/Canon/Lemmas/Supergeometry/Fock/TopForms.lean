import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.GluedVacuum
import Canon.Lemmas.Supergeometry.Fock.Bordism
import Canon.Lemmas.Supergeometry.Fock.TopPower
import Canon.Lemmas.Supergeometry.Fock.Universal

/-!
# The vacua of top forms

The functionals on some pieces that vanish at the ends have top forms, each of which gives a vacuum
in the Fock space.

## Main definitions

* `Fock.Pieces.ofForm`: the vacuum of a top form.

## Main results

* `Fock.Pieces.bijective_ofForm`: without ends all elements of the Fock space are such vacua.
* `Fock.Iso.map_ofForm`, `Fock.Iso.union_ofForm`: the images and the products of vacua.
* `Fock.Bordism.IsGluing.glue_foldr_act`: if ends act on the vacuum of a bordism that is glued to
  another one, their pieces are paired with the pieces without ends that arise.
-/

open Module Function
open ExteriorAlgebra (ιMulti)

noncomputable section

universe u

namespace Fock

variable {A B C : Pieces.{u}} {N N' N'' : Type*} [AddCommGroup N] [Module ℝ N] [AddCommGroup N']
  [Module ℝ N'] [AddCommGroup N''] [Module ℝ N''] {k l : ℕ}

namespace Pieces

variable (A) in
/-- The quadratic form on the ends that belongs to their action. -/
def form : QuadraticForm ℝ (Chain A.End) :=
  LinearMap.BilinMap.toQuadraticMap (-(.snd ℝ (Chain A.Piece) _ ∘ₗ A.isEnds.pair).compl₂
    (.fst ℝ _ (Dual ℝ (Chain A.Piece)) ∘ₗ A.isEnds.pair))

theorem polar_form {u : Chain A.End} (hu : (A.isEnds.pair u).1 = 0) (v : Chain A.End) :
    QuadraticMap.polar A.form v u = -(A.isEnds.pair u).2 (A.isEnds.pair v).1 := by
  rw [form, LinearMap.BilinMap.polar_toQuadraticMap]
  simp [hu]

variable (A) in
/-- The pieces as spinors with boundary values. -/
def filling : FurtherNotions.Filling A.form (Chain A.Piece) where
  pair := .fst ℝ _ _ ∘ₗ A.isEnds.pair
  extend := -.snd ℝ _ _ ∘ₗ A.isEnds.pair
  extend_pair _ := rfl
  pair_eq_zero v hv := by
    have := Fintype.ofFinite A.End
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun f => ?_
    obtain ⟨u, hu⟩ := Chain.exists_coeff_eq (fun e => A.sign e * f (.of (A.piece e))) fun e => by
      rw [A.isEnds.map_neg, A.isEnds.sign_neg, Chain.of_neg, map_neg, mul_neg]
    have hu' e : 2 * A.sign e * Chain.coeff e u = 2 * f (.of (A.piece e)) := by
      rw [hu, ← mul_assoc, mul_assoc 2, A.isEnds.sign_mul_self, mul_one]
    have h₀ : (A.isEnds.pair u).1 = 0 :=
      A.isEnds.fst_pair_eq_zero_iff.2 ⟨(2 : ℝ) • f, fun e => (hu' e).symm⟩
    have h := polar_form h₀ v
    rw [hv u h₀, eq_comm, neg_eq_zero] at h
    refine (mul_eq_zero.1 (Eq.trans ?_ h)).resolve_left (two_ne_zero (α := ℝ))
    refine LinearMap.congr_fun (f := (2 : ℝ) • f ∘ₗ .fst ℝ _ _ ∘ₗ A.isEnds.pair)
      (g := (A.isEnds.pair u).2 ∘ₗ .fst ℝ _ _ ∘ₗ A.isEnds.pair) (Chain.hom_ext fun e => ?_) v
    have := (A.isEnds.green u e).trans (hu' e)
    rw [h₀, map_zero, mul_zero, add_zero] at this
    simp [A.isEnds.pair_of, this]

theorem mem_vanishing_of_pair {f : Dual ℝ (Chain A.Piece)} (hf : ∀ u, f (A.filling.pair u) = 0) :
    f ∈ vanishing A.piece := fun e =>
  (congrArg f (congrArg Prod.fst (A.isEnds.pair_of e)).symm).trans (hf (.of e))

variable (A) in
theorem relations_eq : relations (functionals (vanishing A.piece)) =
    FurtherNotions.contractions (LinearMap.range A.filling.pair) := by
  refine le_antisymm (relations_le ?_) (FurtherNotions.contractions_le fun f hf z => ?_)
  · rintro _ ⟨f, hf, rfl⟩ z
    refine (congrArg (· ∈ _) (op_zero_left f z)).mpr (neg_mem ?_)
    refine FurtherNotions.contractLeft_mem_contractions ?_ z
    rintro _ ⟨u, rfl⟩
    exact A.isEnds.apply_fst_pair hf u
  · have := neg_mem (op_mem (mem_functionals (mem_vanishing_of_pair fun u => hf _ ⟨u, rfl⟩)) z)
    rwa [op_zero_left, neg_neg] at this

variable (A) in
/-- The Fock space of the pieces is that of the spinors. -/
def fockEquiv : FurtherNotions.Fock A.filling ≃ₗ[ℝ] A.Space :=
  Submodule.quotEquivOfEq _ _ A.relations_eq.symm

theorem fockEquiv_mk (z : ExteriorAlgebra ℝ (Chain A.Piece)) :
    A.fockEquiv (.mk A.filling z) = A.toSpace z :=
  rfl

theorem isKernel (e : N ≃ₗ[ℝ] vanishing A.piece) :
    A.filling.IsKernel ((vanishing A.piece).subtype ∘ₗ e.toLinearMap) where
  injective := Subtype.val_injective.comp e.injective
  mem_range f hf :=
    ⟨e.symm ⟨f, mem_vanishing_of_pair hf⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  apply_pair n := A.isEnds.apply_fst_pair (e n).2

/-- The vacuum of a top form on the functionals that vanish at the ends. -/
def ofForm (e : N ≃ₗ[ℝ] vanishing A.piece) (hk : Module.rank ℝ N = k) :
    (N [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] A.Space :=
  have := Module.finite_of_rank_eq_nat hk
  A.fockEquiv.toLinearMap ∘ₗ FurtherNotions.Fock.vacuum (isKernel e) (finrank_eq_of_rank_eq hk)

variable {e : N ≃ₗ[ℝ] vanishing A.piece} {hk : Module.rank ℝ N = k}

/-- The vacuum of a determinant is a product. -/
theorem ofForm_eq {d : N [⋀^Fin k]→ₗ[ℝ] ℝ} {f : Fin k → Chain A.Piece}
    (h : ∀ a, d a = (Matrix.of fun i j => (e (a i)).1 (f j)).det) :
    ofForm e hk d = A.toSpace (ιMulti ℝ k f) :=
  have := Module.finite_of_rank_eq_nat hk
  congrArg A.fockEquiv (FurtherNotions.Fock.vacuum_eq (isKernel e) (finrank_eq_of_rank_eq hk) h)

/-- The vacua are the multiples of a product that is dual to a basis. -/
theorem ofForm_eq_smul {b : Fin k → N} {c : Fin k → Chain A.Piece}
    (h : ∀ i j, (e (b i)).1 (c j) = (1 : Matrix (Fin k) (Fin k) ℝ) i j)
    (d : N [⋀^Fin k]→ₗ[ℝ] ℝ) : ofForm e hk d = d b • A.toSpace (ιMulti ℝ k c) :=
  have := Module.finite_of_rank_eq_nat hk
  (congrArg A.fockEquiv (FurtherNotions.Fock.vacuum_eq_smul (isKernel e) (finrank_eq_of_rank_eq hk) h
    d)).trans (map_smul _ _ _)

theorem exists_dual (e : N ≃ₗ[ℝ] vanishing A.piece) (hk : Module.rank ℝ N = k) :
    ∃ (b : Fin k → N) (c : Fin k → Chain A.Piece),
      ∀ i j, (e (b i)).1 (c j) = (1 : Matrix (Fin k) (Fin k) ℝ) i j :=
  have := Module.finite_of_rank_eq_nat hk
  FurtherNotions.Filling.IsKernel.exists_dual (isKernel e) (finrank_eq_of_rank_eq hk)

theorem ofForm_const (e : N ≃ₗ[ℝ] vanishing A.piece) (hk : Module.rank ℝ N = (0 : ℕ)) (r : ℝ) :
    ofForm e hk (.constOfIsEmpty ℝ _ _ r) = r • A.toSpace 1 := by
  rw [ofForm_eq_smul (b := finZeroElim) (c := finZeroElim) finZeroElim,
    ExteriorAlgebra.ιMulti_zero_apply]
  rfl

theorem parity_ofForm (d : N [⋀^Fin k]→ₗ[ℝ] ℝ) :
    A.parity (ofForm e hk d) = (-1 : ℤ) ^ k • ofForm e hk d := by
  obtain ⟨b, c, h⟩ := exists_dual e hk
  rw [ofForm_eq_smul h, map_smul, Space.parity_mk, involute_ιMulti, map_smul, smul_comm,
    neg_one_pow_zsmul]


/-- Without ends all elements of the Fock space are vacua of top forms. -/
theorem bijective_ofForm [IsEmpty A.End] : Bijective (ofForm (k := k) e hk) := by
  have := Module.finite_of_rank_eq_nat hk
  obtain ⟨b, c, h⟩ := exists_dual e hk
  have hv f : f ∈ vanishing A.piece := fun e => isEmptyElim e
  have hr : relations (functionals (vanishing A.piece)) = contractions (Chain A.Piece) := by
    refine le_antisymm (relations_le ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨f, -, rfl⟩ z
      exact (op_zero_left f z).symm ▸ neg_mem (Submodule.subset_span ⟨f, z, rfl⟩)
    · rintro _ ⟨f, z, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).1 (mk_contract (hv f) z)
  have hN : finrank ℝ N = k := finrank_eq_of_rank_eq hk
  have hC : finrank ℝ (Chain A.Piece) = k := by
    rw [← Subspace.dual_finrank_eq, ← hN, e.finrank_eq, Submodule.eq_top_iff'.2 hv, finrank_top]
  have hb : LinearIndependent ℝ b := Fintype.linearIndependent_iff.2 fun g hg j => by
    have := congrArg (fun n => (e n).1 (c j)) hg
    simpa [h, Matrix.one_apply] using this
  have hc : LinearIndependent ℝ c := Fintype.linearIndependent_iff.2 fun g hg i => by
    have := congrArg (e (b i)).1 hg
    simpa [h, Matrix.one_apply] using this
  let b' := basisOfLinearIndependentOfCardEqFinrank' b hb ((Fintype.card_fin k).trans hN.symm)
  let c' := basisOfLinearIndependentOfCardEqFinrank' c hc ((Fintype.card_fin k).trans hC.symm)
  have hb' : ⇑b' = b := coe_basisOfLinearIndependentOfCardEqFinrank' ..
  have hc' : ⇑c' = c := coe_basisOfLinearIndependentOfCardEqFinrank' ..
  refine ⟨(injective_iff_map_eq_zero _).2 fun d hd => ?_, fun z => ?_⟩
  · rw [ofForm_eq_smul h, smul_eq_zero] at hd
    refine (d.eq_smul_basis_det b').trans ((congrArg (· • b'.det) ?_).trans (zero_smul ℝ _))
    refine hb' ▸ hd.resolve_right fun h₀ => ιMulti_basis_notMem c' ?_
    exact hr ▸ hc' ▸ (Submodule.Quotient.mk_eq_zero _).1 h₀
  · obtain ⟨z, rfl⟩ := A.toSpace_surjective z
    obtain ⟨x, hx⟩ := exists_basis_quotient c'
    have hz := x.sum_repr (Submodule.Quotient.mk z)
    rw [Fintype.sum_unique, hx, hc', ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hz
    generalize x.repr _ default = r at hz
    refine ⟨r • b'.det, ?_⟩
    rw [ofForm_eq_smul h, AlternatingMap.smul_apply, ← hb', b'.det_self, smul_eq_mul, mul_one]
    exact (map_smul _ _ _).symm.trans ((Submodule.Quotient.eq _).2 (hr ▸ hz))

end Pieces
open Pieces

namespace Iso

/-- The image of a vacuum. -/
theorem map_ofForm (f : Iso A B) {e : N ≃ₗ[ℝ] vanishing A.piece} {hk : Module.rank ℝ N = k}
    {e' : N' ≃ₗ[ℝ] vanishing B.piece} {hk' : Module.rank ℝ N' = k} {p : N' →ₗ[ℝ] N}
    (hp : ∀ n x, (e (p n)).1 (.of x) = (e' n).1 (.of (f.onPiece x))) (d : N [⋀^Fin k]→ₗ[ℝ] ℝ) :
    f.map (ofForm e hk d) = ofForm e' hk' (d.compLinearMap p) := by
  obtain ⟨b, c, h⟩ := exists_dual e' hk'
  have hp' n : (e (p n)).1 = (e' n).1 ∘ₗ f.onChain := Chain.hom_ext fun x => by
    rw [hp, LinearMap.comp_apply, Chain.map_of]
  have hf : f.onChain ∘ₗ f.symm.onChain = .id := Chain.hom_ext fun x => by
    rw [LinearMap.comp_apply, Chain.map_of, Chain.map_of, f.apply_symm]
    rfl
  have hf' v : f.onChain (f.symm.onChain v) = v := LinearMap.congr_fun hf v
  rw [ofForm_eq_smul h, ofForm_eq_smul (b := p ∘ b) (c := f.symm.onChain ∘ c) fun i j => by
    rw [← h i j, comp_apply, hp', LinearMap.comp_apply, comp_apply, hf'], map_smul, map_mk,
    ExteriorAlgebra.map_apply_ιMulti]
  exact congrArg (fun c => d (p ∘ b) • B.toSpace (ιMulti ℝ k c)) (funext fun i => hf' (c i))

/-- Functionals on two sets of pieces that vanish at the ends are restrictions of one on the
disjoint union. -/
theorem exists_vanishing (U : Iso (A.sum B) C) (f : vanishing A.piece) (g : vanishing B.piece) :
    ∃ h : vanishing C.piece, (∀ x, h.1 (.of (U.left x)) = f.1 (.of x)) ∧
      ∀ x, h.1 (.of (U.right x)) = g.1 (.of x) := by
  let F : (A.sum B).Piece → ℝ := Sum.elim (fun x => f.1 (.of x)) fun x => g.1 (.of x)
  have hF x : F (-x) = -F x := by
    rcases x with x | x
    exacts [(congrArg f.1 (Chain.of_neg x)).trans (map_neg _ _),
      (congrArg g.1 (Chain.of_neg x)).trans (map_neg _ _)]
  let h : Dual ℝ (Chain C.Piece) := Chain.lift (fun y => F (U.symm.onPiece y)) fun y =>
    (congrArg F (U.symm.piece_neg y)).trans (hF _)
  have hh x : h (.of (U.onPiece x)) = F x :=
    (Chain.lift_of _ _ _).trans (congrArg F (U.symm_apply x))
  refine ⟨⟨h, fun e => ?_⟩, fun x => hh _, fun x => hh _⟩
  obtain ⟨e | e, rfl⟩ := U.bijective_end.2 e
  exacts [(congrArg (fun y => h (.of y)) (U.piece_end _)).trans ((hh _).trans (f.2 e)),
    (congrArg (fun y => h (.of y)) (U.piece_end _)).trans ((hh _).trans (g.2 e))]

/-- The product of two vacua. -/
theorem union_ofForm (U : Iso (A.sum B) C) {e : N ≃ₗ[ℝ] vanishing A.piece}
    {hk : Module.rank ℝ N = k} {e' : N' ≃ₗ[ℝ] vanishing B.piece} {hl : Module.rank ℝ N' = l}
    {e'' : N'' ≃ₗ[ℝ] vanishing C.piece} {hkl : Module.rank ℝ N'' = (k + l : ℕ)}
    {p : N'' →ₗ[ℝ] N} {q : N'' →ₗ[ℝ] N'}
    (hp : ∀ n x, (e (p n)).1 (.of x) = (e'' n).1 (.of (U.left x)))
    (hq : ∀ n x, (e' (q n)).1 (.of x) = (e'' n).1 (.of (U.right x))) {d₁ d₂ d}
    (hd : ∀ a b, (∀ i, q (a i) = 0) → (∀ i, p (b i) = 0) →
      d (Fin.append a b) = d₁ (p ∘ a) * d₂ (q ∘ b)) :
    U.union (ofForm e hk d₁) (ofForm e' hl d₂) = ofForm e'' hkl d := by
  obtain ⟨b₁, c₁, h₁⟩ := exists_dual e hk
  obtain ⟨b₂, c₂, h₂⟩ := exists_dual e' hl
  have hpq a b : ∃ n, p n = a ∧ q n = b := by
    obtain ⟨h, hf, hg⟩ := U.exists_vanishing (e a) (e' b)
    refine ⟨e''.symm h, e.injective (Subtype.ext (Chain.hom_ext fun x => ?_)),
      e'.injective (Subtype.ext (Chain.hom_ext fun x => ?_))⟩
    · rw [hp, e''.apply_symm_apply, hf]
    · rw [hq, e''.apply_symm_apply, hg]
  have hp' n : (e'' n).1 ∘ₗ Chain.map U.left U.left_neg = (e (p n)).1 :=
    Chain.hom_ext fun x => by rw [LinearMap.comp_apply, Chain.map_of, hp]
  have hq' n : (e'' n).1 ∘ₗ Chain.map U.right U.right_neg = (e' (q n)).1 :=
    Chain.hom_ext fun x => by rw [LinearMap.comp_apply, Chain.map_of, hq]
  replace hp' n v := LinearMap.congr_fun (hp' n) v
  replace hq' n v := LinearMap.congr_fun (hq' n) v
  simp only [LinearMap.comp_apply] at hp' hq'
  choose r hr hr' using fun i => hpq (b₁ i) 0
  choose t ht ht' using fun i => hpq 0 (b₂ i)
  have h : ∀ i j, (e'' (Fin.append r t i)).1 (Fin.append (Chain.map U.left U.left_neg ∘ c₁)
      (Chain.map U.right U.right_neg ∘ c₂) j) =
        (1 : Matrix (Fin (k + l)) (Fin (k + l)) ℝ) i j := fun i j => by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simp [hp', hr, h₁, Matrix.one_apply]
      | right j => simp [hq', hr', Matrix.one_apply, Fin.ext_iff]; omega
    | right i =>
      induction j using Fin.addCases with
      | left j => simp [hp', ht, Matrix.one_apply, Fin.ext_iff]; omega
      | right j => simp [hq', ht', h₂, Matrix.one_apply]
  rw [ofForm_eq_smul h₁, ofForm_eq_smul h₂, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    union_toSpace, ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti,
    ExteriorAlgebra.ιMulti_mul_ιMulti, ofForm_eq_smul h, hd r t hr' ht, mul_comm]
  exact congrArg₂ (fun a b => (d₁ a * d₂ b) • _) (funext fun i => (hr i).symm)
    (funext fun i => (ht' i).symm)

end Iso

/-- Products of fewer pieces than there are without ends vanish in the Fock space. -/
theorem Pieces.toSpace_eq_zero (e : N ≃ₗ[ℝ] vanishing A.piece) (hk : Module.rank ℝ N = k)
    {z : ExteriorAlgebra ℝ (Chain A.Piece)} (hz : z ∈ FurtherNotions.lowDegree ℝ _ k) :
    A.toSpace z = 0 :=
  have := Module.finite_of_rank_eq_nat hk
  (congrArg A.fockEquiv (FurtherNotions.Fock.mk_eq_zero_of_lowDegree (isKernel e)
    ((finrank_eq_of_rank_eq hk).symm ▸ hz))).trans (map_zero _)

/-- The image of a product of pieces in the Fock space of the glued pieces. -/
theorem Cut.glue_toSpace (c : Cut A B) (e : N ≃ₗ[ℝ] vanishing B.piece) (hk : Module.rank ℝ N = k)
    {z : ExteriorAlgebra ℝ (Chain A.Piece)} {f : Fin k → Chain A.Piece}
    (hz : z - ιMulti ℝ k f ∈ FurtherNotions.lowDegree ℝ _ k) :
    c.glue (A.toSpace z) = B.toSpace (ιMulti ℝ k (c.isCut.proj ∘ f)) := by
  let β := c.isCut.exists_form.choose
  have hβ : LinearMap.IsAlt β := c.isCut.exists_form.choose_spec.1
  have h := add_mem (FurtherNotions.wick_mem_lowDegree hβ hz)
    (FurtherNotions.wick_sub_mem_lowDegree hβ (FurtherNotions.ιMulti_mem_pow f))
  rw [map_sub, sub_add_sub_cancel] at h
  have h' := toSpace_eq_zero e hk (FurtherNotions.map_mem_lowDegree c.isCut.proj h)
  rwa [map_sub, map_sub, sub_eq_zero, ExteriorAlgebra.map_apply_ιMulti] at h'

/-- The successive actions of some ends on the Fock space. -/
theorem Pieces.foldr_act (L : List (Chain A.End)) (z : ExteriorAlgebra ℝ (Chain A.Piece)) :
    L.foldr (fun u z => A.isEnds.act u z) (A.toSpace z) =
      A.toSpace (L.foldr (fun u z => FurtherNotions.Fock.preAct A.filling u z) z) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [List.foldr_cons, ih, List.foldr_cons]
    refine congrArg A.toSpace (?_ : op (A.isEnds.pair u) _ = _)
    rw [FurtherNotions.Fock.preAct_apply, op_apply, sub_eq_add_neg, ← LinearMap.neg_apply, ← map_neg]
    rfl

namespace Bordism.IsGluing

variable {P Q R : Points.{u}} {B₂ : Bordism Q R} {B₁ : Bordism P Q} {B : Bordism P R}
  {l : B₂.Piece → B.Piece} {r : B₁.Piece → B.Piece}

/-- Ends of a bordism that act before gluing give the vacuum of a determinant, in which their pieces
are paired with the pieces without ends that arise. -/
theorem glue_foldr_act (h : IsGluing B₂ B₁ B l r) {e : N ≃ₗ[ℝ] vanishing B.pieces.piece}
    {hk : Module.rank ℝ N = k} (u : Fin k → Chain B₁.pieces.End) {d : N [⋀^Fin k]→ₗ[ℝ] ℝ}
    (hd : ∀ a, d a = (Matrix.of fun i j => (e (a i)).1
      (Chain.map r h.right_neg (B₁.pieces.isEnds.pair (u j)).1)).det) :
    h.glue (B₂.pieces.toSpace 1) ((List.ofFn u).foldr (fun u z => B₁.pieces.isEnds.act u z)
      (B₁.pieces.toSpace 1)) = ofForm e hk d := by
  have h₁ := FurtherNotions.map_mem_lowDegree (Chain.map (inr (A := B₂.pieces)) inr_neg)
    (FurtherNotions.Fock.foldr_preAct_sub_mem (D := B₁.pieces.filling) u)
  rw [map_sub, ExteriorAlgebra.map_apply_ιMulti] at h₁
  rw [Pieces.foldr_act, glue_apply, mul_mk, map_one, one_mul, ofForm_eq hd]
  refine (h.cut.glue_toSpace e hk h₁).trans ?_
  refine congrArg (fun f => B.pieces.toSpace (ιMulti ℝ k f)) (funext fun i => ?_)
  refine LinearMap.congr_fun (Chain.hom_ext fun x => ?_ :
    h.cut.isCut.proj ∘ₗ Chain.map inr inr_neg = Chain.map r h.right_neg) _
  rw [LinearMap.comp_apply, Chain.map_of, Chain.map_of]
  exact (Chain.map_of r h.right_neg x).symm

end Bordism.IsGluing

end Fock

end
