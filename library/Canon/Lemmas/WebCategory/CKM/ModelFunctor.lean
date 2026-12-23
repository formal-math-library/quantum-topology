/-
The exterior algebra model as a functor to representations of `U_q(sl_n)`.
-/
import Canon.Lemmas.QuantumGroup.ExteriorPowerHom
import Canon.Lemmas.WebCategory.CKM.ModelDescent
import Canon.Lemmas.WebCategory.StrandRealization
import Canon.Skein.Spider.CKMGamma
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The model is a functor to representations of `U_q(sl_n)`

* `Skein.CKM.realization`: the strands as quantum exterior powers and their duals.
* `Skein.CKM.isRealizable_piece`: cups, caps and vertices are homomorphisms.
-/

open CategoryTheory MonoidalCategory PresentedBicategory TensorProduct QuantumGroup
open QuantumGroup.exteriorPower QuantumGroup.ExteriorWebs Finset
open Skein.PlanarWebSignature

namespace Skein.CKM

noncomputable section

variable {K : Type} [Field K] {n : ℕ} (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The coordinates of the dual of degree `k`: the values at the basis. -/
def dualCoord (k : ℕ) : Module.Dual K (Subsets n k →₀ K) →ₗ[K] (Finset (Fin n) →₀ K) :=
  toWedge k ∘ₗ
    (Module.Basis.toDualEquiv
      (Finsupp.basisSingleOne :
        Module.Basis (Subsets n k) K (Subsets n k →₀ K))).symm.toLinearMap

omit hq in
/-- The coordinates of a member of the dual basis. -/
theorem dualCoord_lapply {k : ℕ} (S : Subsets n k) :
    dualCoord k (Finsupp.lapply S : Module.Dual K (Subsets n k →₀ K)) = Finsupp.single S.1 1 := by
  have h : Module.Basis.toDualEquiv (Finsupp.basisSingleOne :
      Module.Basis (Subsets n k) K (Subsets n k →₀ K)) (Finsupp.single S 1) =
      (Finsupp.lapply S : Module.Dual K (Subsets n k →₀ K)) := by
    refine Finsupp.lhom_ext fun T c => ?_
    rw [Module.Basis.toDualEquiv_apply, ← Finsupp.smul_single_one T c, map_smul, map_smul]
    have := Module.Basis.toDual_apply (Finsupp.basisSingleOne (R := K) (ι := Subsets n k)) S T
    simp only [Finsupp.coe_basisSingleOne] at this
    rw [this, Finsupp.lapply_apply, Finsupp.single_apply]
    simp [eq_comm]
  rw [dualCoord, LinearMap.comp_apply, LinearEquiv.coe_coe, ← h, LinearEquiv.symm_apply_apply,
    toWedge_single]

omit hq in
/-- The coordinates of degree `k` are the combinations of the `k`-element subsets. -/
theorem range_toWedge (k : ℕ) :
    LinearMap.range (toWedge (K := K) (n := n) k) = Finsupp.supported K K {T | T.card = k} := by
  rw [LinearMap.range_eq_map, ← Finsupp.supported_univ, toWedge,
    Finsupp.lmapDomain_supported, Set.image_univ, Subtype.range_coe_subtype]

/-- The coordinates of a strand. -/
def strandCoord (c : (signature n).Colour) :
    (strandRep n q c).V →ₗ[K] (Finset (Fin n) →₀ K) :=
  if h : c.2 = 1 then toWedge c.1.1 ∘ₗ (eqToHom (if_pos h : strandRep n q c = _)).1
  else dualCoord c.1.1 ∘ₗ (eqToHom (if_neg h : strandRep n q c = _)).1

/-- The coordinates of a strand determine a vector. -/
theorem strandCoord_injective (c : (signature n).Colour) :
    Function.Injective (strandCoord q c) := by
  obtain ⟨k, e⟩ := c
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact toWedge_injective k.1
  · exact (toWedge_injective k.1).comp (LinearEquiv.injective _)

/-- The coordinates of a strand are the combinations of its subsets. -/
theorem range_strandCoord (c : (signature n).Colour) :
    LinearMap.range (strandCoord q c) =
      Finsupp.supported K K {T | (model n q).ok c T} := by
  obtain ⟨k, e⟩ := c
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact range_toWedge k.1
  · refine Eq.trans ?_ (range_toWedge k.1)
    exact LinearMap.range_comp_of_range_eq_top (toWedge k.1)
      (f := (Module.Basis.toDualEquiv (Finsupp.basisSingleOne :
        Module.Basis (Subsets n k.1) K (Subsets n k.1 →₀ K))).symm.toLinearMap)
      (LinearEquiv.range _)

/-- The strands as quantum exterior powers and their duals. -/
def realization : StrandRealization (model n q)
    (Uq K q (RootDatum.rootLattice (glCartan n))) where
  obj := strandRep n q
  coord := strandCoord q
  coord_injective := strandCoord_injective q
  range_coord := range_strandCoord q

omit hq in
/-- A sum over the basis of degree `k` is one over the `k`-element subsets. -/
theorem sum_subsets {M : Type*} [AddCommMonoid M] (k : ℕ) (f : Finset (Fin n) → M) :
    ∑ S : Subsets n k, f S.1 = ∑ T ∈ univ.powersetCard k, f T :=
  (sum_subtype _ (fun T => by simp) f).symm

omit hq in
/-- The coevaluation by the basis of subsets. -/
theorem coevaluation_eq_sum (k : ℕ) : coevaluation K (Subsets n k →₀ K) 1 =
    ∑ S : Subsets n k, Finsupp.single S 1 ⊗ₜ[K] Finsupp.lapply S := by
  refine LinearMap.tensorDualToEnd_injective ?_
  rw [LinearMap.tensorDualToEnd_coevaluation]
  refine LinearMap.ext fun w => ?_
  simp [LinearMap.tensorDualToEnd_tmul, map_sum]

omit hq in
/-- The operator of one piece alone. -/
theorem stateOp_layer_nil (p : (signature n).Piece) (t : List (Finset (Fin n))) :
    stateOp (model n q).loc (layer K [] p []) (Finsupp.single t 1) = pieceOp q p t := by
  have h := modelOp_layer q p (l := []) (r := []) (pre := []) (t := t) (post := []) rfl rfl
  simp only [List.nil_append, List.append_nil] at h
  refine h.trans ?_
  induction pieceOp q p t using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg]
  | single s c => simp

omit hq in
/-- The operator of a cup. -/
theorem pieceOp_cup (c : (signature n).Colour) (t : List (Finset (Fin n))) :
    pieceOp q (Piece.cup c) t =
      ∑ T ∈ univ.powersetCard c.1.1, cupWeight q c T • Finsupp.single [T, T] 1 := rfl

/-- The coordinates of a pair of strands, from those of the strands. -/
def pairCoord {V W : Type} [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    (f : V →ₗ[K] (Finset (Fin n) →₀ K)) (g : W →ₗ[K] (Finset (Fin n) →₀ K)) :
    V ⊗[K] W →ₗ[K] (List (Finset (Fin n)) →₀ K) :=
  Finsupp.lmapDomain K K (fun p => [p.1, p.2]) ∘ₗ
    (finsuppTensorFinsupp' K (Finset (Fin n)) (Finset (Fin n))).toLinearMap ∘ₗ TensorProduct.map f g

omit hq in
/-- The coordinates of a pair of basis vectors. -/
theorem pairCoord_tmul {V W : Type} [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    (f : V →ₗ[K] (Finset (Fin n) →₀ K)) (g : W →ₗ[K] (Finset (Fin n) →₀ K)) {a : V} {b : W}
    {T U : Finset (Fin n)} {r s : K} (ha : f a = Finsupp.single T r)
    (hb : g b = Finsupp.single U s) : pairCoord f g (a ⊗ₜ b) = Finsupp.single [T, U] (r * s) := by
  rw [pairCoord, LinearMap.comp_apply, LinearMap.comp_apply, map_tmul, ha, hb,
    LinearEquiv.coe_coe, finsuppTensorFinsupp'_single_tmul_single, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

/-- The coordinates of a pair in two words of one strand. -/
theorem wordCoord_whiskerLeft_rightUnitor_inv (c d : (signature n).Colour)
    (z : (strandRep n q c).V ⊗[K] (strandRep n q d).V) :
    (realization q).wordCoord [c, d] ((strandRep n q c ◁ (ρ_ (strandRep n q d)).inv).1 z) =
      pairCoord (strandCoord q c) (strandCoord q d) z := by
  induction z using TensorProduct.induction_on with
  | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans (map_zero _).symm)
  | add a b ha hb =>
    refine ((congrArg _ (map_add (strandRep n q c ◁ (ρ_ (strandRep n q d)).inv).1 a b)).trans
      (map_add _ _ _)).trans ?_
    exact (congrArg₂ (· + ·) ha hb).trans (map_add _ a b).symm
  | tmul a b =>
    change StrandRealization.consLists K _ (strandCoord q c a ⊗ₜ[K]
      StrandRealization.consLists K _ (strandCoord q d b ⊗ₜ[K] Finsupp.single [] 1)) = _
    rw [pairCoord, LinearMap.comp_apply, LinearMap.comp_apply, map_tmul]
    generalize strandCoord q c a = x, strandCoord q d b = y
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [add_tmul, map_add, hf, hg]
    | single A r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [add_tmul, tmul_add, map_add, hf, hg]
      | single B t => simp

/-- The coordinates of a vector of one strand as a word. -/
theorem wordCoord_rightUnitor_inv (c : (signature n).Colour) (a : (strandRep n q c).V) :
    (realization q).wordCoord [c] ((ρ_ (strandRep n q c)).inv.1 a) =
      Finsupp.mapDomain (fun T => [T]) (strandCoord q c a) := by
  change StrandRealization.consLists K _ (strandCoord q c a ⊗ₜ[K] Finsupp.single [] 1) = _
  generalize strandCoord q c a = x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_tmul, map_add, hf, hg, Finsupp.mapDomain_add]
  | single A r => simp

/-- A homomorphism into two strands as one into their word. -/
def toPair {c d : (signature n).Colour}
    {W : Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n)))}
    (f : W ⟶ strandRep n q c ⊗ strandRep n q d) :
    W ⟶ tensorWord (realization q).obj [c, d] :=
  f ≫ strandRep n q c ◁ (ρ_ (strandRep n q d)).inv

/-- The coordinates of the values of a homomorphism into two strands. -/
theorem wordCoord_toPair {c d : (signature n).Colour}
    {W : Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n)))}
    (f : W ⟶ strandRep n q c ⊗ strandRep n q d) (w : W.V) :
    (realization q).wordCoord [c, d] ((toPair q f).1 w) =
      pairCoord (strandCoord q c) (strandCoord q d) (f.1 w) :=
  wordCoord_whiskerLeft_rightUnitor_inv q c d (f.1 w)

/-- A homomorphism out of two strands as one out of their word. -/
def fromPair {c d : (signature n).Colour}
    {W : Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n)))}
    (f : strandRep n q c ⊗ strandRep n q d ⟶ W) :
    tensorWord (realization q).obj [c, d] ⟶ W :=
  strandRep n q c ◁ (ρ_ (strandRep n q d)).hom ≫ f

/-- A homomorphism out of two strands on a pair of basis vectors. -/
theorem fromPair_apply {c d : (signature n).Colour}
    {W : Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n)))}
    (f : strandRep n q c ⊗ strandRep n q d ⟶ W) (a : (strandRep n q c).V)
    (b : (strandRep n q d).V) :
    (fromPair q f).1 ((strandRep n q c ◁ (ρ_ (strandRep n q d)).inv).1 (a ⊗ₜ[K] b)) =
      f.1 (a ⊗ₜ[K] b) :=
  congrArg f.1 (congrArg (a ⊗ₜ[K] ·) (one_smul K b))

/-- A realizing homomorphism out of two strands, checked on pairs of basis vectors. -/
theorem realizes_fromPair {c d : (signature n).Colour} {y : List (signature n).Colour}
    {m : (signature n).Diagram K} (f : strandRep n q c ⊗ strandRep n q d ⟶
      tensorWord (realization q).obj y)
    (h : ∀ T U : Finset (Fin n), (model n q).ok c T → (model n q).ok d U → ∃ a b,
      strandCoord q c a = Finsupp.single T 1 ∧ strandCoord q d b = Finsupp.single U 1 ∧
        (realization q).wordCoord y (f.1 (a ⊗ₜ[K] b)) =
          modelOp q m (Finsupp.single [T, U] 1)) :
    (realization q).Realizes m (fromPair q f) := by
  refine StrandRealization.realizes_of_states fun s hs => ?_
  cases hs with | cons hT hs => cases hs with | cons hU hs =>
  cases hs
  obtain ⟨a, b, ha, hb, e⟩ := h _ _ hT hU
  refine ⟨(strandRep n q c ◁ (ρ_ (strandRep n q d)).inv).1 (a ⊗ₜ[K] b), ?_, ?_⟩
  · rw [wordCoord_whiskerLeft_rightUnitor_inv, pairCoord_tmul _ _ ha hb, one_mul]
  · exact (congrArg _ (fromPair_apply q f a b)).trans e

/-- A realizing homomorphism out of one strand, checked on basis vectors. -/
theorem realizes_fromOne {c : (signature n).Colour} {y : List (signature n).Colour}
    {m : (signature n).Diagram K} (f : strandRep n q c ⟶ tensorWord (realization q).obj y)
    (h : ∀ T : Finset (Fin n), (model n q).ok c T → ∃ a,
      strandCoord q c a = Finsupp.single T 1 ∧
        (realization q).wordCoord y (f.1 a) = modelOp q m (Finsupp.single [T] 1)) :
    (realization q).Realizes (x := [c]) m ((ρ_ (strandRep n q c)).hom ≫ f) := by
  refine StrandRealization.realizes_of_states fun s hs => ?_
  cases hs with | cons hT hs =>
  cases hs
  obtain ⟨a, ha, e⟩ := h _ hT
  refine ⟨(ρ_ (strandRep n q c)).inv.1 a, ?_, ?_⟩
  · rw [wordCoord_rightUnitor_inv, ha, Finsupp.mapDomain_single]
  · exact (congrArg (fun z => (realization q).wordCoord y (f.1 z)) (one_smul K a)).trans e

/-- A realizing homomorphism out of the empty word, checked at `1`. -/
theorem realizes_fromNil {y : List (signature n).Colour} {m : (signature n).Diagram K}
    (f : 𝟙_ (Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n)))) ⟶
      tensorWord (realization q).obj y)
    (h : (realization q).wordCoord y (f.1 (1 : K)) = modelOp q m (Finsupp.single [] 1)) :
    (realization q).Realizes (x := []) m f := by
  refine StrandRealization.realizes_of_states fun s hs => ?_
  cases hs
  exact ⟨(1 : K), rfl, h⟩

/-- Cups are realized. -/
theorem isRealizable_cup (c : (signature n).Colour) :
    (realization q).IsRealizable [] [c, (signature n).dual c] (layer K [] (.cup c) []) := by
  obtain ⟨k, e⟩ := c
  rcases Int.units_eq_one_or e with rfl | rfl
  · let f : 𝟙_ _ ⟶ strandRep n q (upward k) ⊗ strandRep n q (downward k) :=
      ⟨coevaluation K (QuantumGroup.exteriorPower n q k.1).V,
        Hopf.isRepHom_coevaluation (QuantumGroup.exteriorPower n q k.1).ρ⟩
    refine ⟨toPair q f, realizes_fromNil q _ ((wordCoord_toPair q f _).trans ?_)⟩
    refine Eq.trans ?_ (stateOp_layer_nil q _ _).symm
    change pairCoord (toWedge k.1) (dualCoord k.1) (coevaluation K (Subsets n k.1 →₀ K) 1) = _
    rw [coevaluation_eq_sum, map_sum]
    refine Eq.trans ?_ (pieceOp_cup q _ _).symm
    rw [← sum_subsets k.1]
    refine sum_congr rfl fun S _ => ?_
    rw [pairCoord_tmul _ _ (toWedge_single k.1 S 1) (dualCoord_lapply S)]
    simp [cupWeight]
  · let f : 𝟙_ _ ⟶ strandRep n q (downward k) ⊗ strandRep n q (upward k) :=
      ⟨pivotCopairing q k.1, isRepHom_pivotCopairing k.1 q⟩
    refine ⟨toPair q f, realizes_fromNil q _ ((wordCoord_toPair q f _).trans ?_)⟩
    refine Eq.trans ?_ (stateOp_layer_nil q _ _).symm
    change pairCoord (dualCoord k.1) (toWedge k.1) (pivotCopairing q k.1 1) = _
    rw [pivotCopairing, LinearMap.toSpanSingleton_apply, one_smul, map_sum]
    refine Eq.trans ?_ (pieceOp_cup q _ _).symm
    rw [← sum_subsets k.1]
    refine sum_congr rfl fun S _ => ?_
    rw [map_smul, pairCoord_tmul _ _ (dualCoord_lapply S) (toWedge_single k.1 S 1)]
    simp [cupWeight, pivotValue_eq, zpow_neg]

/-- Caps are realized. -/
theorem isRealizable_cap (c : (signature n).Colour) :
    (realization q).IsRealizable [c, (signature n).dual c] [] (layer K [] (.cap c) []) := by
  obtain ⟨k, e⟩ := c
  rcases Int.units_eq_one_or e with rfl | rfl
  · let f : strandRep n q (upward k) ⊗ strandRep n q (downward k) ⟶
        tensorWord (realization q).obj [] :=
      ⟨pivotPairing q k.1, isRepHom_pivotPairing k.1 q⟩
    refine ⟨fromPair q f, realizes_fromPair q f fun T U hT hU => ?_⟩
    let S : Subsets n k.1 := ⟨T, hT⟩
    let S' : Subsets n k.1 := ⟨U, hU⟩
    refine ⟨Finsupp.single S 1, (Finsupp.lapply S' : Module.Dual K (Subsets n k.1 →₀ K)),
      toWedge_single k.1 S 1, dualCoord_lapply S', ?_⟩
    refine Eq.trans ?_ (stateOp_layer_nil q _ _).symm
    change Finsupp.single [] (pivotPairing q k.1 (Finsupp.single S 1 ⊗ₜ[K]
      (Finsupp.lapply S' : Module.Dual K (Subsets n k.1 →₀ K)))) = _
    simp only [pivotPairing, lift.tmul, Finsupp.linearCombination_single, one_smul,
      LinearMap.smul_apply, Module.Dual.eval_apply, Finsupp.lapply_apply, pieceOp, capWeight,
      pivotValue_eq]
    by_cases h : T = U
    · simp [h, S, S']
    · simp [h, S, S', Subtype.ext_iff]
  · let f : strandRep n q (downward k) ⊗ strandRep n q (upward k) ⟶
        tensorWord (realization q).obj [] :=
      ⟨contractLeft K (Subsets n k.1 →₀ K),
        Hopf.isRepHom_contractLeft (exteriorPower.rep n k.1 q hq.out)⟩
    refine ⟨fromPair q f, realizes_fromPair q f fun T U hT hU => ?_⟩
    let S : Subsets n k.1 := ⟨T, hT⟩
    let S' : Subsets n k.1 := ⟨U, hU⟩
    refine ⟨(Finsupp.lapply S : Module.Dual K (Subsets n k.1 →₀ K)), Finsupp.single S' 1,
      dualCoord_lapply S, toWedge_single k.1 S' 1, ?_⟩
    refine Eq.trans ?_ (stateOp_layer_nil q _ _).symm
    change Finsupp.single [] ((Finsupp.single S' (1 : K) : Subsets n k.1 →₀ K) S) = _
    simp only [pieceOp, capWeight]
    by_cases h : T = U
    · simp [h, S, S']
    · simp [h, S, S', Subtype.ext_iff]

/-- The merge web is the wedge. -/
theorem isRealizable_mergeWeb (k l : Label n) (h : k.1 + l.1 < n) :
    (realization q).IsRealizable [upward k, upward l] [upward (k.add l h)]
      (mergeWeb K k.1 l.1) := by
  let g : strandRep n q (upward k) ⊗ strandRep n q (upward l) ⟶
      strandRep n q (upward (k.add l h)) :=
    ⟨wedge q k.1 l.1, isRepHom_wedge k.1 l.1 q⟩
  let f : strandRep n q (upward k) ⊗ strandRep n q (upward l) ⟶
      tensorWord (realization q).obj [upward (k.add l h)] :=
    g ≫ (ρ_ (strandRep n q (upward (k.add l h)))).inv
  refine ⟨fromPair q f, realizes_fromPair q f fun T U hT hU => ?_⟩
  let S : Subsets n k.1 := ⟨T, hT⟩
  let S' : Subsets n l.1 := ⟨U, hU⟩
  refine ⟨Finsupp.single S 1, Finsupp.single S' 1, toWedge_single k.1 S 1,
    toWedge_single l.1 S' 1, (wordCoord_rightUnitor_inv q (upward (k.add l h)) _).trans ?_⟩
  have e := modelOp_mergeWeb q h.le hT hU
  rw [strandState_of_mem k.2, strandState_of_mem l.2] at e
  refine Eq.trans ?_ e.symm
  change Finsupp.mapDomain (fun T => [T]) (toWedge (k.1 + l.1) (wedge q k.1 l.1
    (Finsupp.single S 1 ⊗ₜ[K] Finsupp.single S' 1))) = _
  rw [toWedge_wedge, map_tmul, toWedge_single, toWedge_single]
  change Finsupp.mapDomain (fun T => [T]) (ExteriorWebs.mul q (bas T ⊗ₜ[K] bas U)) = _
  rw [mul_bas, toState, Finsupp.lmapDomain_apply]
  refine congrArg (fun g => Finsupp.mapDomain g (mulBas q T U)) (funext fun R => ?_)
  rw [strandState_of_mem ⟨by have := k.2; omega, h⟩]

omit hq in
/-- The coordinates of a comultiplication are the states of a split. -/
theorem pairCoord_comultiply (k l : Label n) (S : Subsets n (k.1 + l.1)) :
    pairCoord (toWedge k.1) (toWedge l.1) (comultiply q k.1 l.1 (Finsupp.single S (1 : K))) =
      pairState n k.1 l.1 (split q k.1 (bas S.1)) := by
  rw [show (bas S.1 : Finset (Fin n) →₀ K) = toWedge (k.1 + l.1) (Finsupp.single S (1 : K)) from
    (toWedge_single _ S 1).symm, ← toWedge_comultiply, pairCoord, pairState, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply]
  refine congrArg (fun g => Finsupp.lmapDomain K K g
    ((finsuppTensorFinsupp' K (Finset (Fin n)) (Finset (Fin n))).toLinearMap _))
    (funext fun p => ?_)
  rw [strandState_of_mem k.2, strandState_of_mem l.2]
  rfl

/-- The split web is the comultiplication. -/
theorem isRealizable_splitWeb (k l : Label n) (h : k.1 + l.1 < n) :
    (realization q).IsRealizable [upward (k.add l h)] [upward k, upward l]
      (splitWeb K k.1 l.1) := by
  let g : strandRep n q (upward (k.add l h)) ⟶
      strandRep n q (upward k) ⊗ strandRep n q (upward l) :=
    ⟨comultiply q k.1 l.1, isRepHom_comultiply k.1 l.1 q⟩
  refine ⟨_, realizes_fromOne q (toPair q g) fun T hT => ?_⟩
  let S : Subsets n (k.1 + l.1) := ⟨T, hT⟩
  refine ⟨Finsupp.single S 1, toWedge_single (k.1 + l.1) S 1, (wordCoord_toPair q g _).trans ?_⟩
  have e := modelOp_splitWeb q h.le hT
  rw [strandState_of_mem ⟨by have := k.2; omega, h⟩] at e
  exact (pairCoord_comultiply q k l S).trans e.symm

/-- The split of `n` is the comultiplication of the wedge of all letters. -/
theorem isRealizable_splitTop (k l : Label n) (h : k.1 + l.1 = n) :
    (realization q).IsRealizable [] [upward k, upward l] (splitWeb K k.1 l.1) := by
  let S : Subsets n (k.1 + l.1) := ⟨univ, by rw [card_univ, Fintype.card_fin, h]⟩
  let g : 𝟙_ _ ⟶ strandRep n q (upward k) ⊗ strandRep n q (upward l) :=
    (⟨LinearMap.toSpanSingleton K _ (Finsupp.single S (1 : K)), isRepHom_top _ q S rfl⟩ :
      𝟙_ _ ⟶ QuantumGroup.exteriorPower n q (k.1 + l.1)) ≫
      (⟨comultiply q k.1 l.1, isRepHom_comultiply k.1 l.1 q⟩ :
        QuantumGroup.exteriorPower n q (k.1 + l.1) ⟶
          QuantumGroup.exteriorPower n q k.1 ⊗ QuantumGroup.exteriorPower n q l.1)
  refine ⟨toPair q g, realizes_fromNil q _ ((wordCoord_toPair q g _).trans ?_)⟩
  have e := modelOp_splitWeb q h.le (S := univ) S.2
  rw [strandState_of_notMem (by omega)] at e
  refine Eq.trans ?_ e.symm
  change pairCoord (toWedge k.1) (toWedge l.1)
    (comultiply q k.1 l.1 ((1 : K) • Finsupp.single S (1 : K))) = _
  rw [one_smul]
  exact pairCoord_comultiply q k l S

/-- The tag web is the pairing of complementary degrees. -/
theorem isRealizable_tagWeb (k : Label n) :
    (realization q).IsRealizable [upward k] [downward k.compl] (tagWeb K k) := by
  have hk : k.1 + k.compl.1 = n := Nat.add_sub_cancel' k.2.2.le
  let g : strandRep n q (upward k) ⟶ strandRep n q (downward k.compl) :=
    ⟨complementPairing q k.1 k.compl.1, isRepHom_complementPairing k.1 k.compl.1 q hk⟩
  let f : strandRep n q (upward k) ⟶ tensorWord (realization q).obj [downward k.compl] :=
    g ≫ (ρ_ (strandRep n q (downward k.compl))).inv
  refine ⟨_, realizes_fromOne q f fun T hT => ?_⟩
  let S : Subsets n k.1 := ⟨T, hT⟩
  let S' : Subsets n k.compl.1 :=
    ⟨Tᶜ, by rw [card_compl, show T.card = k.1 from hT, Fintype.card_fin]; rfl⟩
  refine ⟨Finsupp.single S 1, toWedge_single k.1 S 1,
    (wordCoord_rightUnitor_inv q (downward k.compl) _).trans ?_⟩
  refine Eq.trans ?_ (modelOp_tagWeb q k hT).symm
  change Finsupp.mapDomain (fun T => [T])
    (dualCoord k.compl.1 (complementPairing q k.1 k.compl.1 (Finsupp.single S 1))) = _
  have e : complementPairing q k.1 k.compl.1 (Finsupp.single S 1) =
      tag q (bas T) (bas Tᶜ) • (Finsupp.lapply S' : Module.Dual K _) := by
    refine Finsupp.lhom_ext fun U c => ?_
    rw [complementPairing_eq_tag _ _ q hk, toWedge_single, toWedge_single,
      show Finsupp.single S.1 (1 : K) = bas T from rfl, ← Finsupp.smul_single_one U.1 c,
      map_smul, show Finsupp.single U.1 (1 : K) = bas U.1 from rfl, tag_bas_bas, tag_bas_bas,
      if_pos rfl, LinearMap.smul_apply, Finsupp.lapply_apply, Finsupp.single_apply]
    by_cases hU : U = S'
    · rw [if_pos (congrArg Subtype.val hU), if_pos hU]
      simp [mul_comm]
    · rw [if_neg (fun h => hU (Subtype.ext h)), if_neg hU, smul_zero, smul_zero]
  rw [e, map_smul, dualCoord_lapply, Finsupp.mapDomain_smul, Finsupp.mapDomain_single]

omit hq in
/-- The operator of a cup alone. -/
theorem modelOp_cup (c : (signature n).Colour) :
    modelOp q (layer K [] (.cup c) []) (Finsupp.single [] 1) =
      ∑ T ∈ univ.powersetCard c.1.1, cupWeight q c T • Finsupp.single [T, T] 1 :=
  stateOp_layer_nil q _ _

omit hq in
/-- The operator of a cap alone. -/
theorem modelOp_cap (c : (signature n).Colour) (T U : Finset (Fin n)) :
    modelOp q (layer K [] (.cap c) []) (Finsupp.single [T, U] 1) =
      if T = U then capWeight q c T • Finsupp.single [] 1 else 0 :=
  stateOp_layer_nil q _ _

/-- Vertices in their first position are realized. -/
theorem isRealizable_vertex_zero (x : VertexKind n) :
    (realization q).IsRealizable [] x.baseLegs (layer K [] (.vertex (⟨x, 0⟩ : Vertex n)) []) := by
  cases x with
  | merge k l h =>
    refine StrandRealization.IsRealizable.congr (((isRealizable_cup q (downward l)).comp
      ((isRealizable_cup q (downward k)).whisk [downward l] [upward l])).comp
        ((isRealizable_mergeWeb q k l h).whisk [downward l, downward k] [])) fun s hs => ?_
    cases hs
    refine Eq.trans ?_ ((stateOp_layer_nil q _ _).trans (pieceOp_vertex_zero q _ _)).symm
    change modelOp q _ _ = _
    rw [modelOp_mul, modelOp_mul, modelOp_cup]
    simp only [map_sum, map_smul, baseVal]
    rw [sum_congr rfl fun U hU => show cupWeight q (downward l) U • modelOp q
        (PresentedBicategory.whisk K [downward l, downward k] [] (mergeWeb K k.1 l.1))
        (modelOp q (PresentedBicategory.whisk K [downward l] [upward l]
          (layer K [] (.cup (downward k)) [])) (Finsupp.single [U, U] 1)) =
      ∑ T ∈ univ.powersetCard k.1, (cupWeight q (downward l) U * cupWeight q (downward k) T) •
        embed K [U, T] [] (toState n (k.1 + l.1) (mulBas q T U)) from ?_]
    · rw [sum_comm]
      refine sum_congr rfl fun T hT => ?_
      refine ((sum_subset (powersetCard_mono (subset_univ Tᶜ)) fun U hU hU' => ?_).symm.trans
        (sum_congr rfl fun U hU => ?_))
      · have hd : ¬Disjoint T U := fun hd => hU' (mem_powersetCard.2
          ⟨fun c hc => mem_compl.2 (disjoint_right.1 hd hc), (mem_powersetCard.1 hU).2⟩)
        rw [mulBas, if_neg hd, map_zero, map_zero, smul_zero]
      · have hd : Disjoint T U := disjoint_compl_right.mono_right (mem_powersetCard.1 hU).1
        rw [mulBas_apply, if_pos ⟨hd, rfl⟩, mulBas, if_pos hd, map_smul, map_smul, toState_bas,
          strandState_of_mem ⟨by have := k.2; omega, h⟩, embed_single, smul_smul]
        congr 1
        simp [cupWeight, pivotExp_union hd, zpow_add, zpow_neg, mul_comm]
    · rw [show (Finsupp.single [U, U] 1 : List (Finset (Fin n)) →₀ K) =
          embed K [U] [U] (Finsupp.single [] 1) by simp,
        modelOp_whisk q _ rfl rfl, modelOp_cup]
      simp only [map_sum, map_smul, smul_sum, embed_single, smul_smul]
      refine sum_congr rfl fun T hT => congrArg _ ?_
      have e := modelOp_mergeWeb q h.le (mem_powersetCard.1 hT).2 (mem_powersetCard.1 hU).2
      rw [strandState_of_mem k.2, strandState_of_mem l.2] at e
      rw [show (Finsupp.single ([U] ++ [T, T] ++ [U]) 1 : List (Finset (Fin n)) →₀ K) =
          embed K [U, T] [] (Finsupp.single ([T] ++ [U]) 1) by simp,
        modelOp_whisk q _ rfl rfl, e]
  | split k l h =>
    refine StrandRealization.IsRealizable.congr ((isRealizable_cup q (downward (k.add l h))).comp
      ((isRealizable_splitWeb q k l h).whisk [downward (k.add l h)] [])) fun s hs => ?_
    cases hs
    refine Eq.trans ?_ ((stateOp_layer_nil q _ _).trans (pieceOp_vertex_zero q _ _)).symm
    change modelOp q _ _ = _
    rw [modelOp_mul, modelOp_cup]
    simp only [map_sum, map_smul, baseVal]
    rw [sum_congr rfl fun S hS => show cupWeight q (downward (k.add l h)) S • modelOp q
        (PresentedBicategory.whisk K [downward (k.add l h)] [] (splitWeb K k.1 l.1))
        (Finsupp.single [S, S] 1) = ∑ T ∈ S.powersetCard k.1,
          (((q ^ (-pivotExp S) : Kˣ) : K) * coord T (S \ T) (split q k.1 (bas S))) •
            Finsupp.single [S, T, S \ T] 1 from ?_]
    · rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun p => ⟨p.2, p.1 \ p.2⟩) (fun p => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      all_goals rintro ⟨A, B⟩ hp
      all_goals simp only [mem_sigma, mem_powersetCard, subset_univ, true_and] at hp ⊢
      · refine ⟨hp.2.2, fun c hc => mem_compl.2 (mem_sdiff.1 hc).2, ?_⟩
        rw [card_sdiff_of_subset hp.2.1, hp.1, hp.2.2]
        exact Nat.add_sub_cancel_left ..
      · refine ⟨?_, subset_union_left, hp.1⟩
        rw [card_union_of_disjoint (disjoint_compl_right.mono_right hp.2.1), hp.1, hp.2.2]
        rfl
      · simp [union_sdiff_of_subset hp.2.1]
      · simp [union_sdiff_left, sdiff_eq_self_of_disjoint (disjoint_compl_left.mono_left hp.2.1)]
      · rw [union_sdiff_of_subset hp.2.1]
    · have e := modelOp_splitWeb q h.le (S := S) (mem_powersetCard.1 hS).2
      rw [strandState_of_mem (a := k.1 + l.1) (k.add l h).2] at e
      rw [show (Finsupp.single [S, S] 1 : List (Finset (Fin n)) →₀ K) =
          embed K [S] [] (Finsupp.single [S] 1) by simp, modelOp_whisk q _ rfl rfl, e]
      conv_lhs => rw [split_bas_eq_sum_coord q k.1 S, map_sum, map_sum, smul_sum]
      refine sum_congr rfl fun T hT => ?_
      rw [map_smul, pairState_bas, map_smul, embed_single, smul_smul,
        strandState_of_mem k.2, strandState_of_mem l.2]
      simp [cupWeight]
  | tagIn k =>
    refine StrandRealization.IsRealizable.congr ((isRealizable_cup q (downward k)).comp
      ((isRealizable_tagWeb q k).whisk [downward k] [])) fun s hs => ?_
    cases hs
    refine Eq.trans ?_ ((stateOp_layer_nil q _ _).trans (pieceOp_vertex_zero q _ _)).symm
    change modelOp q _ _ = _
    rw [modelOp_mul, modelOp_cup]
    simp only [map_sum, map_smul, baseVal]
    refine sum_congr rfl fun T hT => ?_
    rw [show (Finsupp.single [T, T] 1 : List (Finset (Fin n)) →₀ K) =
        embed K [T] [] (Finsupp.single [T] 1) by simp, modelOp_whisk q _ rfl rfl,
      modelOp_tagWeb q k (mem_powersetCard.1 hT).2, map_smul, embed_single, smul_smul]
    simp [cupWeight]
  | tagOut k =>
    have hk : k.compl.1 + k.1 = n := Nat.sub_add_cancel k.2.2.le
    refine StrandRealization.IsRealizable.congr (((isRealizable_cup q (upward k)).comp
      ((isRealizable_splitTop q k.compl k hk).whisk [upward k] [downward k])).comp
        ((isRealizable_cap q (upward k)).whisk [upward k, upward k.compl] [])) fun s hs => ?_
    cases hs
    refine Eq.trans ?_ ((stateOp_layer_nil q _ _).trans (pieceOp_vertex_zero q _ _)).symm
    change modelOp q _ _ = _
    rw [modelOp_mul, modelOp_mul, modelOp_cup]
    simp only [map_sum, map_smul, baseVal]
    refine sum_congr rfl fun T hT => ?_
    have hT' : T.card = k.1 := (mem_powersetCard.1 hT).2
    have e := modelOp_splitWeb q hk.le (S := univ) (by rw [card_univ, Fintype.card_fin, hk])
    rw [strandState_of_notMem (by omega)] at e
    rw [show (Finsupp.single [T, T] 1 : List (Finset (Fin n)) →₀ K) =
        embed K [T] [T] (Finsupp.single [] 1) by simp, modelOp_whisk q _ rfl rfl, e,
      split_bas_eq_sum_coord q k.compl.1 univ, map_sum, map_sum, map_sum, smul_sum,
      sum_eq_single Tᶜ]
    · rw [map_smul, pairState_bas, map_smul, map_smul, embed_single, ← compl_eq_univ_sdiff,
        compl_compl, strandState_of_mem k.2, strandState_of_mem k.compl.2,
        show (Finsupp.single ([T] ++ ([Tᶜ] ++ [T]) ++ [T]) 1 : List (Finset (Fin n)) →₀ K) =
          embed K [T, Tᶜ] [] (Finsupp.single [T, T] 1) by simp,
        modelOp_whisk q _ rfl rfl, modelOp_cap]
      simp [cupWeight, capWeight, mul_comm]
      rfl
    · intro A _ hA
      rw [map_smul, pairState_bas, map_smul, map_smul, embed_single, ← compl_eq_univ_sdiff,
        strandState_of_mem k.2, strandState_of_mem k.compl.2,
        show (Finsupp.single ([T] ++ ([A] ++ [Aᶜ]) ++ [T]) 1 : List (Finset (Fin n)) →₀ K) =
          embed K [T, A] [] (Finsupp.single [Aᶜ, T] 1) by simp,
        modelOp_whisk q _ rfl rfl, modelOp_cap,
        if_neg (fun he => hA (by rw [← he, compl_compl]))]
      simp
    · intro h'
      exact absurd (mem_powersetCard.2 ⟨subset_univ _, by
        rw [card_compl, hT', Fintype.card_fin]; rfl⟩) h'

/-- Every piece is realized. -/
theorem isRealizable_piece (p : (signature n).Piece) :
    (realization q).IsRealizable p.dom p.cod (layer K [] p []) := by
  cases p with
  | cup c => exact isRealizable_cup q c
  | cap c => exact isRealizable_cap q c
  | vertex w =>
    obtain ⟨x, i, hi⟩ := w
    induction i with
    | zero =>
      have h := isRealizable_vertex_zero q x
      rw [← List.rotate_zero x.baseLegs] at h
      exact h
    | succ i ih =>
      have hi' : i < x.arity := Nat.lt_of_succ_lt hi
      have hv : (signature n).turn (⟨x, ⟨i, hi'⟩⟩ : Vertex n) = ⟨x, ⟨i + 1, hi⟩⟩ := by
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        change ((⟨i, hi'⟩ : Fin x.arity) + 1).1 = i + 1
        simp [Fin.val_add, Nat.mod_eq_of_lt hi]
      obtain ⟨c, t, hct⟩ : ∃ c t, (signature n).legs (⟨x, ⟨i, hi'⟩⟩ : Vertex n) = c :: t := by
        refine List.exists_cons_of_ne_nil fun he => ?_
        have hlen := congrArg List.length he
        simp [signature, x.length_baseLegs] at hlen
        omega
      have hmove := PlanarWebSignature.IsotopyMove.turn (⟨x, ⟨i, hi'⟩⟩ : Vertex n) c t hct
      have hlegs : (signature n).legs ((signature n).turn (⟨x, ⟨i, hi'⟩⟩ : Vertex n)) =
          t ++ [c] := by
        refine ((signature n).legs_turn _).trans ?_
        rw [hct]
        simp [List.rotate_cons_succ]
      have hl := StrandRealization.isRealizable_layerProd (R := realization q)
        (x := []) (y := t ++ [c])
        (d := [([], .cup ((signature n).dual c), []), ([(signature n).dual c],
          .vertex (⟨x, ⟨i, hi'⟩⟩ : Vertex n), [c]), ([], .cap ((signature n).dual c), t ++ [c])])
        (by simp [isDiag_cons_iff, isDiag_nil_iff, Piece.dom, Piece.cod, hct,
          (signature n).dual_dual])
        (fun l hl => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          exacts [isRealizable_cup q _, ih hi', isRealizable_cap q _])
      have h := hl.congr fun s hs => modelOp_isotopyMove q hmove hs
      rw [← hlegs, hv] at h
      simpa [layerProd, Piece.dom, Piece.cod, layer, hv] using h

end

end Skein.CKM
