/-
The action of U_q(g_2) on tensor powers of its seven-dimensional module, in coordinates.
-/
import Canon.Lemmas.Skein.Spider.B2.Monomial
import Canon.Lemmas.Skein.Spider.G2.WeightPaths
import Canon.Lemmas.WebCategory.StrandRealization
import Canon.Skein.Spider.G2Functor

/-!
# The action on tensor powers in coordinates

The labels `0, ..., 6` stand for the weight basis of the seven-dimensional module.  A state is a
list of labels, and the generators of `U_q(g_2)` act on states by lists of monomials in `q` and
`[2]`, through the coproduct `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`.

* `Skein.G2.Gen`: the generators, `Skein.G2.Gen.act` their action on states.
* `Skein.G2.actOp`: the action on combinations of states.
* `Skein.G2.strandModelRealization`: the coordinates of the module.
* `Skein.G2.wordCoord_rho`: the generators act by `actOp` in coordinates.
* `Skein.G2.exists_hom_of_commutes`: an operator that commutes with all generators is a morphism.
-/

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory TensorProduct

namespace Skein.G2

open PlanarWebSignature

/-- The exponent of `q` by which `K_i` acts on a label. -/
def torusExponent (i : Fin 2) (a : Label) : ℤ :=
  (![1, 3] i : ℤ) * G2Fundamental.weight a i

/-- The raising operators on one label. -/
def raise : Fin 2 → Label → List (B2.Mono × Label)
  | 0, 1 => [(1, 0)]
  | 0, 3 => [(⟨1, 0, 1⟩, 2)]
  | 0, 4 => [(1, 3)]
  | 0, 6 => [(1, 5)]
  | 1, 2 => [(1, 1)]
  | 1, 5 => [(1, 4)]
  | _, _ => []

/-- The lowering operators on one label. -/
def lower : Fin 2 → Label → List (B2.Mono × Label)
  | 0, 0 => [(1, 1)]
  | 0, 2 => [(1, 3)]
  | 0, 3 => [(⟨1, 0, 1⟩, 4)]
  | 0, 5 => [(1, 6)]
  | 1, 1 => [(1, 2)]
  | 1, 4 => [(1, 5)]
  | _, _ => []

/-- A generator of `U_q(g_2)`. -/
inductive Gen where
  /-- A generator `E_i`. -/
  | raising (i : Fin 2)
  /-- A generator `F_i`. -/
  | lowering (i : Fin 2)
  /-- A generator `K_i`. -/
  | torus (i : Fin 2)
  deriving DecidableEq

namespace Gen

/-- All generators. -/
def all : List Gen :=
  [raising 0, raising 1, lowering 0, lowering 1, torus 0, torus 1]

/-- Every generator is listed. -/
theorem mem_all (g : Gen) : g ∈ all := by
  rcases g with i | i | i <;> fin_cases i <;> simp [all]

/-- The exponent of `q` by which `K_i` acts on a state. -/
def stateExponent (i : Fin 2) (s : List Label) : ℤ :=
  (s.map (torusExponent i)).sum

/-- The action of a generator on a state. -/
def act : Gen → List Label → List (B2.Mono × List Label)
  | torus i, s => [(⟨1, stateExponent i s, 0⟩, s)]
  | raising _, [] => []
  | lowering _, [] => []
  | raising i, a :: s =>
      ((raise i a).map fun p => (⟨1, stateExponent i s, 0⟩ * p.1, p.2 :: s)) ++
        (act (raising i) s).map fun p => (p.1, a :: p.2)
  | lowering i, a :: s =>
      ((lower i a).map fun p => (p.1, p.2 :: s)) ++
        (act (lowering i) s).map fun p => (⟨1, -torusExponent i a, 0⟩ * p.1, a :: p.2)

/-- The element of `U_q(g_2)` of a generator. -/
noncomputable def elt {K : Type} [Field K] (q : Kˣ) :
    Gen → Uq K q (RootDatum.rootLattice CartanDatum.typeG2)
  | raising i => Uq.E K q _ i
  | lowering i => Uq.F K q _ i
  | torus i => Uq.K K q _ (Finsupp.single i 1)

end Gen

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

/-- The action of a generator on combinations of states. -/
def actOp (g : Gen) : (List Label →₀ K) →ₗ[K] (List Label →₀ K) :=
  Finsupp.linearCombination K fun s => B2.Mono.vec q (g.act s)

/-- The action on one state. -/
@[simp] theorem actOp_single (g : Gen) (s : List Label) :
    actOp q g (Finsupp.single s 1) = B2.Mono.vec q (g.act s) := by
  simp [actOp]

/-- The action of a generator on one label. -/
def labelOpOf (g : Gen) : (Label →₀ K) →ₗ[K] (Label →₀ K) :=
  Finsupp.linearCombination K fun a =>
    match g with
    | .raising i => ((raise i a).map fun p => Finsupp.single p.2 (B2.Mono.eval q p.1)).sum
    | .lowering i => ((lower i a).map fun p => Finsupp.single p.2 (B2.Mono.eval q p.1)).sum
    | .torus i => Finsupp.single a ((q ^ torusExponent i a : Kˣ) : K)

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

include hq in
/-- At a parameter that is not a root of unity `[2]` is not zero. -/
theorem qInt_two_ne_zero : qInt q 2 ≠ 0 := fun h => by
  refine pow_sub_inv_pow_ne_zero q two_ne_zero ?_
  rw [qInt_two_eq] at h
  simp only [← inv_pow, Units.val_pow_eq_pow_val]
  linear_combination ((q : K) - ((q⁻¹ : Kˣ) : K)) * h

/-- The coordinates of the module. -/
def strandCoord (c : singleSignature.Colour) : (G2Fundamental.V q).V →ₗ[K] (Label →₀ K) :=
  (Finsupp.linearEquivFunOnFinite K K (Fin 7)).symm.toLinearMap

/-- A generator acts on the module by its matrix. -/
theorem fundamental_rho (g : Gen) (a : Fin 7 → K) : (G2Fundamental.V q).ρ (g.elt q) a =
    Matrix.mulVec (match g with
      | .raising i => G2Fundamental.e q i
      | .lowering i => G2Fundamental.f q i
      | .torus i => weightTorus CartanDatum.typeG2 q G2Fundamental.weight i) a := by
  rcases g with i | i | i
  · exact LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 7))
      (Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i)) a
  · exact LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 7))
      (Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i)) a
  · exact LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 7))
      (Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i)) a

/-- The coordinate at a label. -/
theorem strandCoord_apply (c : singleSignature.Colour) (a : Fin 7 → K) (b : Label) :
    strandCoord q c a b = a b := rfl

omit hq in
/-- The raising matrices are the raising operators on labels. -/
theorem e_apply (i : Fin 2) (b j : Label) : G2Fundamental.e q i b j =
    ((raise i j).map fun p => Finsupp.single p.2 (B2.Mono.eval q p.1)).sum b := by
  fin_cases i <;> fin_cases j <;> fin_cases b <;>
    simp [raise, G2Fundamental.e, B2.Mono.eval_mk]

omit hq in
/-- The lowering matrices are the lowering operators on labels. -/
theorem f_apply (i : Fin 2) (b j : Label) : G2Fundamental.f q i b j =
    ((lower i j).map fun p => Finsupp.single p.2 (B2.Mono.eval q p.1)).sum b := by
  fin_cases i <;> fin_cases j <;> fin_cases b <;>
    simp [lower, G2Fundamental.f, B2.Mono.eval_mk]

/-- The generators act on coordinates by their operators on labels. -/
theorem strandCoord_rho (g : Gen) (c : singleSignature.Colour) (a : (G2Fundamental.V q).V) :
    strandCoord q c ((G2Fundamental.V q).ρ (g.elt q) a) = labelOpOf q g (strandCoord q c a) := by
  suffices h : strandCoord q c ∘ₗ ((G2Fundamental.V q).ρ (g.elt q)) =
      labelOpOf q g ∘ₗ strandCoord q c from LinearMap.congr_fun h a
  refine (Pi.basisFun K (Fin 7)).ext fun j => ?_
  change strandCoord q c ((G2Fundamental.V q).ρ (g.elt q) (Pi.basisFun K (Fin 7) j)) =
    labelOpOf q g ((Finsupp.linearEquivFunOnFinite K K (Fin 7)).symm (Pi.basisFun K (Fin 7) j))
  rw [fundamental_rho]
  simp only [Pi.basisFun_apply, Matrix.mulVec_single_one,
    Finsupp.linearEquivFunOnFinite_symm_single]
  refine Finsupp.ext fun b => (strandCoord_apply q c _ b).trans ?_
  rcases g with i | i | i
  · simpa [labelOpOf] using e_apply q i b j
  · simpa [labelOpOf] using f_apply q i b j
  · by_cases h : b = j
    · subst h
      simp [labelOpOf, weightTorus, torusExponent, ← zpow_natCast, ← zpow_mul, CartanDatum.typeG2]
      fin_cases i <;> simp
    · simp [labelOpOf, weightTorus, Matrix.diagonal_apply_ne _ h, Finsupp.single_eq_of_ne h]

/-- A list of weighted labels in front of a weighted state. -/
theorem vec_map_cons_state (l : List (B2.Mono × Label)) (m : B2.Mono) (s : List Label) :
    B2.Mono.vec q (l.map fun p => (m * p.1, p.2 :: s)) = StrandRealization.consLists K Label
      ((l.map fun p => Finsupp.single p.2 (B2.Mono.eval q p.1)).sum ⊗ₜ[K]
        Finsupp.single s (B2.Mono.eval q m)) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, add_tmul, map_add, B2.Mono.vec_cons, ih,
      StrandRealization.consLists_single, B2.Mono.eval_mul q (qInt_two_ne_zero q), mul_comm]

/-- A weighted label in front of a list of weighted states. -/
theorem vec_map_cons_label (m : B2.Mono) (a : Label) (l : List (B2.Mono × List Label)) :
    B2.Mono.vec q (l.map fun p => (m * p.1, a :: p.2)) = StrandRealization.consLists K Label
      (Finsupp.single a (B2.Mono.eval q m) ⊗ₜ[K] B2.Mono.vec q l) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨n, t⟩ := p
    simp only [List.map_cons, B2.Mono.vec_cons, tmul_add, map_add, ih,
      StrandRealization.consLists_single, B2.Mono.eval_mul q (qInt_two_ne_zero q)]

omit hq in
/-- A list of weighted labels in front of a state. -/
theorem vec_map_state (l : List (B2.Mono × Label)) (s : List Label) :
    B2.Mono.vec q (l.map fun p => (p.1, p.2 :: s)) = StrandRealization.consLists K Label
      ((l.map fun p => Finsupp.single p.2 (B2.Mono.eval q p.1)).sum ⊗ₜ[K]
        Finsupp.single s 1) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, add_tmul, map_add, B2.Mono.vec_cons, ih,
      StrandRealization.consLists_single, mul_one]

omit hq in
/-- A label in front of a list of weighted states. -/
theorem vec_map_cons (a : Label) (l : List (B2.Mono × List Label)) :
    B2.Mono.vec q (l.map fun p => (p.1, a :: p.2)) = StrandRealization.consLists K Label
      (Finsupp.single a 1 ⊗ₜ[K] B2.Mono.vec q l) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨n, t⟩ := p
    simp only [List.map_cons, B2.Mono.vec_cons, tmul_add, map_add, ih,
      StrandRealization.consLists_single, one_mul]

/-- The inverse torus operator on one label. -/
def torusInv (i : Fin 2) : (Label →₀ K) →ₗ[K] (Label →₀ K) :=
  Finsupp.linearCombination K fun a => Finsupp.single a ((q ^ (-torusExponent i a) : Kˣ) : K)

/-- What a generator does to a label in front of states. -/
def headOp (g : Gen) : (Label →₀ K) ⊗[K] (List Label →₀ K) →ₗ[K] (List Label →₀ K) :=
  StrandRealization.consLists K Label ∘ₗ match g with
    | .raising i => TensorProduct.map (labelOpOf q (.raising i)) (actOp q (.torus i)) +
        TensorProduct.map LinearMap.id (actOp q (.raising i))
    | .lowering i => TensorProduct.map (labelOpOf q (.lowering i)) LinearMap.id +
        TensorProduct.map (torusInv q i) (actOp q (.lowering i))
    | .torus i => TensorProduct.map (labelOpOf q (.torus i)) (actOp q (.torus i))

/-- The operators of the generators on a label in front of states. -/
theorem actOp_consLists (g : Gen) :
    actOp q g ∘ₗ StrandRealization.consLists K Label = headOp q g := by
  refine TensorProduct.ext ?_
  refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  rcases g with i | i | i <;>
    simp [headOp, Gen.act, B2.Mono.vec_append, B2.Mono.vec_singleton, vec_map_cons_state,
      vec_map_cons_label, vec_map_state, vec_map_cons, labelOpOf, torusInv, B2.Mono.eval_mk,
      Gen.stateExponent, zpow_add]

/-- The coordinates underlying any strand model on the labels. -/
def strandModelRealization (M : StrandModel K (Piece.dom (S := singleSignature))
    (Piece.cod (S := singleSignature)) Label) (h : ∀ c a, M.ok c a) :
    StrandRealization M (Uq K q (RootDatum.rootLattice CartanDatum.typeG2)) where
  obj := fun _ => G2Fundamental.V q
  coord := strandCoord q
  coord_injective _ := (Finsupp.linearEquivFunOnFinite K K (Fin 7)).symm.injective
  range_coord c := by
    rw [show {a | M.ok c a} = Set.univ from Set.eq_univ_of_forall (h c), Finsupp.supported_univ]
    exact LinearEquiv.range (Finsupp.linearEquivFunOnFinite K K (Fin 7)).symm

variable {M : StrandModel K (Piece.dom (S := singleSignature))
    (Piece.cod (S := singleSignature)) Label}
  (hM : ∀ c a, M.ok c a)

/-- The generators act on a tensor word by their operators on states. -/
theorem wordCoord_rho (g : Gen) : ∀ (x : List singleSignature.Colour)
    (a : (tensorWord (fun _ => G2Fundamental.V q) x).V),
    (strandModelRealization q M hM).wordCoord x ((tensorWord (fun _ => G2Fundamental.V q) x).ρ (g.elt q) a) =
      actOp q g ((strandModelRealization q M hM).wordCoord x a)
  | [], (a : K) => by
    obtain ⟨hK, hEF⟩ := (Uq.uniqueHopfAlgebra K q
      (RootDatum.rootLattice CartanDatum.typeG2)).default.2.2
    change Finsupp.single ([] : List Label) (Hopf.trivialRep K _ (g.elt q) a) =
      actOp q g (Finsupp.single [] a)
    rw [← Finsupp.smul_single_one ([] : List Label) a, map_smul, actOp_single]
    rcases g with i | i | i
    · simp [Gen.elt, Gen.act, Hopf.trivialRep, (hEF i).2.2.1]
    · simp [Gen.elt, Gen.act, Hopf.trivialRep, (hEF i).2.2.2.1]
    · simp [Gen.elt, Gen.act, Hopf.trivialRep, (hK (Finsupp.single i 1)).2.1,
        B2.Mono.vec_singleton, Gen.stateExponent, B2.Mono.eval]
  | c :: x, a => by
    obtain ⟨hK, hEF⟩ := (Uq.uniqueHopfAlgebra K q
      (RootDatum.rootLattice CartanDatum.typeG2)).default.2.2
    suffices h : (strandModelRealization q M hM).wordCoord (c :: x) ∘ₗ
        (tensorWord (fun _ => G2Fundamental.V q) (c :: x)).ρ (g.elt q) =
          actOp q g ∘ₗ (strandModelRealization q M hM).wordCoord (c :: x) from
      LinearMap.congr_fun h a
    refine TensorProduct.ext' fun u w => ?_
    change StrandRealization.consLists K Label (TensorProduct.map _ _
        (Hopf.tensorRep (G2Fundamental.V q).ρ (tensorWord (fun _ => G2Fundamental.V q) x).ρ (g.elt q)
          (u ⊗ₜ[K] w))) =
      (actOp q g ∘ₗ StrandRealization.consLists K Label) (strandCoord q c u ⊗ₜ[K]
        (strandModelRealization q M hM).wordCoord x w)
    rw [actOp_consLists]
    rcases g with i | i | i
    · rw [Gen.elt, Hopf.tensorRep_of_comul_eq _ _ (hEF i).1]
      simp only [headOp, LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.map_tmul, map_add]
      congr 2
      · exact congrArg₂ (· ⊗ₜ[K] ·) (strandCoord_rho q (.raising i) c u)
          (wordCoord_rho (.torus i) x w)
      · exact congrArg (_ ⊗ₜ[K] ·) (wordCoord_rho (.raising i) x w)
    · have hF : Hopf.tensorRep (G2Fundamental.V q).ρ (tensorWord (fun _ => G2Fundamental.V q) x).ρ
          (Uq.F K q _ i) = TensorProduct.map ((G2Fundamental.V q).ρ (Uq.F K q _ i)) LinearMap.id +
            TensorProduct.map ((G2Fundamental.V q).ρ (Uq.K K q _ (-Finsupp.single i 1)))
              ((tensorWord (fun _ => G2Fundamental.V q) x).ρ (Uq.F K q _ i)) := by
        rw [Hopf.tensorRep_apply, (hEF i).2.1]
        simp only [map_add, Algebra.TensorProduct.map_tmul, map_one,
          Module.endTensorEndAlgHom_apply]
        rfl
      rw [Gen.elt, hF]
      simp only [headOp, LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.map_tmul, map_add]
      congr 2
      · exact congrArg (· ⊗ₜ[K] _) (strandCoord_rho q (.lowering i) c u)
      · refine congrArg₂ (· ⊗ₜ[K] ·) ?_ (wordCoord_rho (.lowering i) x w)
        have hinv : ((G2Fundamental.V q).ρ (Uq.K K q _ (Finsupp.single i 1)))
            ((G2Fundamental.V q).ρ (Uq.K K q _ (-Finsupp.single i 1)) u) = u := by
          rw [← Module.End.mul_apply, ← map_mul, Uq.K_mul_K, add_neg_cancel, Uq.K_zero, map_one,
            Module.End.one_apply]
        conv_rhs => rw [← hinv]
        change strandCoord q c _ = _
        rw [show strandCoord q c ((G2Fundamental.V q).ρ (Uq.K K q _ (Finsupp.single i 1)) _) = _ from
          strandCoord_rho q (.torus i) c _]
        generalize strandCoord q c _ = v
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add f f' hf hf' => rw [map_add, map_add, ← hf, ← hf']
        | single b r => simp [labelOpOf, torusInv, zpow_neg, zpow_ne_zero]
    · rw [Gen.elt, Hopf.tensorRep_of_isGroupLikeElem _ _ ⟨(hK _).2.1, (hK _).1⟩]
      simp only [headOp, LinearMap.comp_apply, TensorProduct.map_tmul]
      exact congrArg (StrandRealization.consLists K Label)
        (congrArg₂ (· ⊗ₜ[K] ·) (strandCoord_rho q (.torus i) c u) (wordCoord_rho (.torus i) x w))

/-- An operator on states that commutes with all generators is a morphism of tensor words. -/
theorem exists_hom_of_commutes {x y : List singleSignature.Colour}
    (L : (List Label →₀ K) →ₗ[K] (List Label →₀ K))
    (hL : ∀ w ∈ Finsupp.supported K K (M.states x), L w ∈ Finsupp.supported K K (M.states y))
    (hc : ∀ g : Gen, ∀ s ∈ M.states x,
      actOp q g (L (Finsupp.single s 1)) = L (actOp q g (Finsupp.single s 1))) :
    ∃ φ : tensorWord (fun _ => G2Fundamental.V q) x ⟶ tensorWord (fun _ => G2Fundamental.V q) y,
      ∀ a, (strandModelRealization q M hM).wordCoord y (φ.1 a) =
        L ((strandModelRealization q M hM).wordCoord x a) := by
  set R := strandModelRealization q M hM with hR
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (R.wordCoord y)
    (LinearMap.ker_eq_bot.2 (R.wordCoord_injective y))
  have hf : ∀ a, R.wordCoord y (p (L (R.wordCoord x a))) = L (R.wordCoord x a) := fun a => by
    obtain ⟨b, hb⟩ : L (R.wordCoord x a) ∈ LinearMap.range (R.wordCoord y) := by
      rw [R.range_wordCoord y]
      exact hL _ (R.wordCoord_mem x a)
    rw [← hb]
    exact congrArg _ (LinearMap.congr_fun hp b)
  let f : (tensorWord (fun _ => G2Fundamental.V q) x).V →ₗ[K] (tensorWord (fun _ => G2Fundamental.V q) y).V :=
    p ∘ₗ L ∘ₗ R.wordCoord x
  have hgen : ∀ g : Gen, ∀ a, f ((tensorWord (fun _ => G2Fundamental.V q) x).ρ (g.elt q) a) =
      (tensorWord (fun _ => G2Fundamental.V q) y).ρ (g.elt q) (f a) := fun g a => by
    refine R.wordCoord_injective y ((hf _).trans ?_)
    refine Eq.trans ?_ ((wordCoord_rho q hM g y (f a)).trans
      (congrArg (actOp q g) (hf a))).symm
    refine (congrArg L (wordCoord_rho q hM g x a)).trans ?_
    exact (map_eq_of_forall_single (actOp q g ∘ₗ L) (L ∘ₗ actOp q g) (fun s hs => hc g s hs)
      (R.wordCoord_mem x a)).symm
  refine ⟨⟨f, Hopf.FDRep.mem_intertwiners (fun u => LinearMap.ext fun a => ?_)⟩, hf⟩
  change f ((tensorWord (fun _ => G2Fundamental.V q) x).ρ u a) = (tensorWord (fun _ => G2Fundamental.V q) y).ρ u (f a)
  induction u using Uq.induction_on generalizing a with
  | algebraMap r => simp
  | E i => exact hgen (.raising i) a
  | F i => exact hgen (.lowering i) a
  | K μ =>
    have hμ : μ ∈ AddSubgroup.closure
        (Set.range fun i : Fin 2 => Finsupp.single i (1 : ℤ)) := by
      rw [addSubgroup_closure_range_single_one]; trivial
    induction hμ using AddSubgroup.closure_induction generalizing a with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact hgen (.torus i) a
    | zero => simp [Uq.K_zero]
    | add μ ν _ _ h h' => simp [← Uq.K_mul_K, h, h']
    | neg μ _ h =>
      have h' := congrArg ((tensorWord (fun _ => G2Fundamental.V q) y).ρ (Uq.K K q _ (-μ)))
        (h ((tensorWord (fun _ => G2Fundamental.V q) x).ρ (Uq.K K q _ (-μ)) a))
      simp only [← Module.End.mul_apply, ← map_mul, Uq.K_mul_K, neg_add_cancel, add_neg_cancel,
        Uq.K_zero, map_one, Module.End.one_apply] at h'
      exact h'.symm
  | add u v hu hv => simp [hu, hv]
  | mul u v hu hv => simp [hu, hv]

end

end Skein.G2
