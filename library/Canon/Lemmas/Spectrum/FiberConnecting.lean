/-
The connecting homomorphism of a homotopy fiber: change of indexing space and exactness.
-/
import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence
import Canon.Lemmas.Spectrum.LoopMapBijective

/-!
# Properties of the connecting homomorphism of a homotopy fiber

An integer `k` is written as `n - dim T` for an indexing space `T`.  Passing from `(T, n)` to
`(T', n + 1)`, with `T'` the sum of `T` and a fixed line, is the bijection
`StableClasses.lineJoin`.  We show that this bijection commutes with the maps induced by
morphisms, with the loop isomorphism and hence with the connecting homomorphism
`∂ : π_{k+1}(Y) → π_k(F(f))`, so that `∂` depends only on `k`.  We also show that `∂` vanishes on
the image of `π_{k+1}(X)`, as in the long exact sequence of Schwede, *Global homotopy theory*,
Proposition 3.1.36.

## Main results

* `CoordinateFree.GPrespectrum.loopMap_lineJoin`: the loop isomorphism commutes with `lineJoin`.
* `CoordinateFree.GPrespectrum.homotopyFiber.connecting_lineJoin`: so does the connecting
  homomorphism.
* `CoordinateFree.GPrespectrum.homotopyFiber.connecting_map`: the composite of `π_{k+1}(f)` and
  the connecting homomorphism is trivial.
-/

universe w u v v₁ v₂

open CategoryTheory OnePoint Topology unitInterval

noncomputable section

namespace CoordinateFree.GPrespectrum

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {X Y : GPrespectrum.{w, u, v} 𝒰}
  {H : Subgroup G} {T T' : 𝒰.indexingSet} {n : ℕ}

/-- Moving a circle coordinate into the indexing space commutes with the map induced by a
morphism. -/
theorem StableClasses.map_lineJoin {A : Type v₁} [TopologicalSpace A] {B : Set A}
    {a : G → A → A} {A' : Type v₂} [TopologicalSpace A'] {B' : Set A'} {a' : G → A' → A'}
    (φ : X ⟶ Y) (L : LineData T T') (κ : ConsData B a B' a')
    (c : X.StableClasses H T' B' a') :
    StableClasses.map φ (StableClasses.lineJoin L κ c) =
      StableClasses.lineJoin L κ (StableClasses.map φ c) := by
  induction c using Quot.ind with
  | mk g =>
    refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
      (StableRep.ext (ContinuousMap.ext fun x => ?_))))
    obtain ⟨p, y⟩ := x
    induction p using OnePoint.rec with
    | infty => exact φ.toHom.map_base _
    | coe p => rfl

/-- The loop isomorphism commutes with moving a circle coordinate into the indexing space. -/
theorem loopMap_lineJoin (L : LineData T T') (c : X.loop.homotopyGroup H T' (n + 1)) :
    loopMap X H T n (StableClasses.lineJoin L (consFin n) c) =
      StableClasses.lineJoin L (consFin (n + 1)) (loopMap X H T' (n + 1) c) := by
  induction c using Quot.ind with
  | mk g =>
    refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
      (StableRep.ext (ContinuousMap.ext fun x => ?_))))
    obtain ⟨p, y⟩ := x
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p =>
      let q := psiSplit L.hT L.hTV g.2.le p
      let s : OnePoint ℝ := .some (L.e q.2)
      have h₁ : (Fin.last (n + 1)).removeNth (Fin.cons s y : Fin (n + 2) → OnePoint ℝ) =
          Fin.cons s ((Fin.last n).removeNth y) := by
        simp only [Fin.removeNth_last]
        exact funext fun i => Fin.cases rfl (fun _ => rfl) i
      have h₂ : (Fin.cons s y : Fin (n + 2) → OnePoint ℝ) (Fin.last (n + 1)) = y (Fin.last n) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      show loopEvalMap X g.1 (g.2.toFun (.some q.1,
          (Fin.cons s ((Fin.last n).removeNth y) : Fin (n + 1) → OnePoint ℝ)), y (Fin.last n)) =
        loopEvalMap X g.1 (g.2.toFun (.some q.1,
          (Fin.last (n + 1)).removeNth (Fin.cons s y : Fin (n + 2) → OnePoint ℝ)),
            (Fin.cons s y : Fin (n + 2) → OnePoint ℝ) (Fin.last (n + 1)))
      rw [h₁, h₂]

/-- The connecting homomorphism commutes with moving a circle coordinate into the indexing
space: it depends only on the integer `k = n - dim T`. -/
theorem homotopyFiber.connecting_lineJoin (f : X ⟶ Y) (L : LineData T T')
    (y : Y.homotopyGroup H T' (n + 2)) :
    homotopyFiber.connecting H T n f (StableClasses.lineJoin L (consFin (n + 1)) y) =
      StableClasses.lineJoin L (consFin n) (homotopyFiber.connecting H T' (n + 1) f y) := by
  obtain ⟨c, rfl⟩ := (loopMap_bijective Y H T' (n + 1)).surjective y
  rw [← loopMap_lineJoin]
  show StableClasses.map _
      ((Equiv.ofBijective _ (loopMap_bijective Y H T n)).symm (loopMap Y H T n _)) =
    StableClasses.lineJoin L (consFin n) (StableClasses.map _
      ((Equiv.ofBijective _ (loopMap_bijective Y H T' (n + 1))).symm (loopMap Y H T' (n + 1) c)))
  rw [Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_symm_apply_apply,
    StableClasses.map_lineJoin]

/-- The constant representative is constant at the base point. -/
theorem constRep_apply {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1) (p : OnePoint ↥(W.1 ⊓ T.1ᗮ))
    (y : Fin n → OnePoint ℝ) :
    (constRep (X := X) (H := H) hTW).toFun (p, y) = X.base W := by
  obtain ⟨t, rfl⟩ := cubeQuot_surjective _ y
  exact fromGenLoopFun_apply _ p t

/-- The loop isomorphism takes the lift of a representative to its class. -/
theorem loopMap_cls_unloopRep {W : 𝒰.indexingSet}
    (g : X.StableRep H T {y : Fin (n + 1) → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W) :
    loopMap X H T n (unloopRep (loopEval_isLoop X) g).cls = g.cls := by
  refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
    (StableRep.ext (ContinuousMap.ext fun x => ?_))))
  show (loopEval X).map W ((unloopRep (loopEval_isLoop X) g).toFun
    (x.1, (Fin.last n).removeNth x.2), x.2 (Fin.last n)) = _
  refine (Pairing.map_unloop (loopEval_isLoop X) (splitLast g) (splitLast_infty g) _ _).trans ?_
  show g.toFun (x.1, Fin.snoc ((Fin.last n).removeNth x.2) (x.2 (Fin.last n))) = _
  rw [Fin.removeNth_last, Fin.snoc_init_self]

/-- The connecting homomorphism vanishes on the image of `π_{k+1}(f)`: for a representative `g`
in `X` the loop `t ↦ f (g (p, (y, t)))` over the base point shrinks in the homotopy fiber through
the pairs of its initial segments and their end points. -/
theorem homotopyFiber.connecting_map (f : X ⟶ Y) (x : X.homotopyGroup H T (n + 1)) :
    homotopyFiber.connecting H T n f (StableClasses.map f x) =
      (constRep (X := homotopyFiber f) (H := H) (W := T) le_rfl).cls := by
  induction x using Quot.ind with
  | mk r =>
    obtain ⟨W, r⟩ := r
    let u := unloopRep (loopEval_isLoop Y) (r.map f)
    let i : Y.loop ⟶ homotopyFiber f := homotopyFiber.inclOf f (loopEvalMap Y) (fun _ _ => rfl)
      (fun _ ω => ω.2) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    have hy : homotopyFiber.connecting H T n f (StableClasses.map f r.cls) = (u.map i).cls := by
      show StableClasses.map i
        ((Equiv.ofBijective _ (loopMap_bijective Y H T n)).symm (r.map f).cls) = _
      rw [← loopMap_cls_unloopRep (r.map f), Equiv.ofBijective_symm_apply_apply]
      rfl
    refine hy.trans (Eq.trans ?_ (StableRep.cls_stab r.le _))
    rw [stab_constRep]
    refine StableRep.Homot.cls_eq ?_
    let last : C(I × ((OnePoint ↥(W.1 ⊓ T.1ᗮ) × (Fin n → OnePoint ℝ)) × I), X.space W) :=
      (splitLast r).comp ⟨fun z => (z.2.1, circleQuot (σ z.1 * z.2.2)), by fun_prop⟩
    have hlast : ∀ s z, last (s, z, 0) = X.base W := fun s z => by
      show splitLast r (z, circleQuot (σ s * 0)) = _
      rw [mul_zero, circleQuot_zero, splitLast_infty]
    let F : C(I × (OnePoint ↥(W.1 ⊓ T.1ᗮ) × (Fin n → OnePoint ℝ)),
        (homotopyFiber f).space W) :=
      ⟨fun z => ⟨((f.toHom.map W).comp (last.comp ((ContinuousMap.const I z.1).prodMk
          ((ContinuousMap.const I z.2).prodMk (ContinuousMap.id I)))), last (z.1, z.2, 1)),
          (congrArg (f.toHom.map W) (hlast z.1 z.2)).trans (f.toHom.map_base W), rfl⟩,
        ((ContinuousMap.continuous_of_continuous_uncurry _ (by
          exact (f.toHom.map W).continuous.comp (last.continuous.comp
            (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))))).prodMk
          (last.continuous.comp (continuous_fst.prodMk
            (continuous_snd.prodMk continuous_const)))).subtype_mk _⟩
    refine ⟨F, fun z => ?_, fun p y => ?_, fun s y => ?_, fun s p y hy => ?_,
      fun s k hk p q y hq => ?_⟩
    · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) ?_)
      · show f.toHom.map W (splitLast r (z, circleQuot (σ 0 * t))) =
          (loopEval Y).map W (u.toFun z, circleQuot t)
        rw [symm_zero, one_mul]
        exact (Pairing.map_unloop _ (splitLast (r.map f)) (splitLast_infty _) z _).symm
      · show splitLast r (z, circleQuot (σ 0 * 1)) = X.base W
        rw [mul_one, symm_zero, circleQuot_one, splitLast_infty]
    · refine Eq.trans ?_ (constRep_apply _ _ _).symm
      refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) ?_)
      · show f.toHom.map W (splitLast r ((.some p, y), circleQuot (σ 1 * t))) = Y.base W
        rw [symm_one, zero_mul, circleQuot_zero, splitLast_infty, f.toHom.map_base]
      · show splitLast r ((.some p, y), circleQuot (σ 1 * 1)) = X.base W
        rw [symm_one, zero_mul, circleQuot_zero, splitLast_infty]
    · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t =>
        (congrArg (f.toHom.map W) (r.map_infty _)).trans (f.toHom.map_base W)) (r.map_infty _))
    · obtain ⟨j, hj⟩ := hy
      have hb : ∀ t : OnePoint ℝ, r.toFun (p, (Fin.snoc y t : Fin (n + 1) → OnePoint ℝ)) =
          X.base W := fun t =>
        r.map_base _ _ ⟨j.castSucc, (Fin.snoc_castSucc (α := fun _ => OnePoint ℝ) t y j).trans hj⟩
      exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t =>
        (congrArg (f.toHom.map W) (hb _)).trans (f.toHom.map_base W)) (hb _))
    · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t =>
        (congrArg (f.toHom.map W) (r.map_act k hk p q _ hq)).trans (f.map_act W k _))
        (r.map_act k hk p q _ hq))

end CoordinateFree.GPrespectrum
