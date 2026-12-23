import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Lifts
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.InverseImageTensor.Derivative
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.InverseImageTensor.Jet
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The connection on the target of a universal multilinear map

If `u` is a universal multilinear map over `f : Y ⟶ X` out of complexes of D-modules, with `X`
smooth over a field, then on each term of its target a vector field acts by
the one operator that gives the derivatives of the values of `u`.  This is a connection without
curvature which the differentials respect: the product connection on the tensor product of the
inverse images.

## Main definitions

* `DerivedGeometry.ValueLeibnizOperator`: operators along a field with these values.
* `DerivedGeometry.inverseImageConnection`: the connection.

## Main results

* `DerivedGeometry.map_inverseImageConnection`: the differentials are horizontal.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap DegreeMultilinearMap LinearOn)
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
  {T : CochainComplex Y.left.Modules ℤ}
  (u : ComplexMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a)) T)

/-- An operator along a vector field on the sections of a term of the target inside an open, with
the derivatives as its values on the values of the map. -/
structure ValueLeibnizOperator (n : ℤ) {V : Y.left.Opens} (v : differentialOperatorsOn Y V)
    (hv : IsVectorField v) where
  /-- The operator on sections. -/
  app (W : Y.left.Opens) (h : W ≤ V) : Γ(T.X n, W) →+ Γ(T.X n, W)
  /-- It commutes with restriction. -/
  res {W W' : Y.left.Opens} (h : W ≤ V) (h' : W' ≤ W) (t : Γ(T.X n, W)) :
    app W' (h'.trans h) ((T.X n).res h' t) = (T.X n).res h' (app W h t)
  /-- The Leibniz rule. -/
  leibniz (W : Y.left.Opens) (h : W ≤ V) (a : Γ(Y.left, W)) (t : Γ(T.X n, W)) :
    app W h (a • t) = v.1 ⟨W, h⟩ a • t + a • app W h t
  /-- The values. -/
  value (U : X.left.Opens) (W : Y.left.Opens) (hV : W ≤ V) (hU : W ≤ f.left ⁻¹ᵁ U)
    (x : SectionTuple K U) :
    app W hV ((T.X n).res hU (u.app U x n)) = multilinearDeriv u hU (hv.restrict hV) x n

variable {u} (hu : u.IsUniversal)

include hu

omit [Smooth X.hom] in
/-- Natural families of additive maps out of the target with a linear difference agree if they
agree on the values. -/
theorem eq_of_values {n : ℤ} {G : Y.left.Modules} {V : Y.left.Opens}
    (E E' : ∀ W, W ≤ V → (Γ(T.X n, W) →+ Γ(G, W)))
    (hE : ∀ {W W'} (h : W ≤ V) (h' : W' ≤ W) (t : Γ(T.X n, W)),
      E W' (h'.trans h) ((T.X n).res h' t) = G.res h' (E W h t))
    (hE' : ∀ {W W'} (h : W ≤ V) (h' : W' ≤ W) (t : Γ(T.X n, W)),
      E' W' (h'.trans h) ((T.X n).res h' t) = G.res h' (E' W h t))
    (hlin : ∀ W h (a : Γ(Y.left, W)) (t : Γ(T.X n, W)),
      E W h (a • t) - E' W h (a • t) = a • (E W h t - E' W h t))
    (hval : ∀ U W (hV : W ≤ V) (hU : W ≤ f.left ⁻¹ᵁ U) (x : SectionTuple K U),
      ∑ a, (x a).1 = n → E W hV ((T.X n).res hU (u.app U x n)) =
        E' W hV ((T.X n).res hU (u.app U x n)))
    (W : Y.left.Opens) (hW : W ≤ V) (t : Γ(T.X n, W)) : E W hW t = E' W hW t := by
  let a : LinearOn V (T.X n) G :=
    { app := fun W h => E W h - E' W h
      app_res := fun h h' t => by
        rw [AddMonoidHom.sub_apply, hE h h', hE' h h']
        exact (map_sub (G.presheaf.map (homOfLE h').op).hom _ _).symm
      app_smul := hlin }
  let b : LinearOn V (T.X n) G :=
    { app := fun _ _ => 0
      app_res := fun _ h' _ => (map_zero (G.presheaf.map (homOfLE h').op).hom).symm
      app_smul := fun _ _ r _ => (smul_zero r).symm }
  refine sub_eq_zero.1 (hu.linearOn_ext (a := a) (b := b) (fun U W hV hU x hx => ?_) W hW t)
  exact sub_eq_zero.2 (hval U W hV hU x hx)

namespace ValueLeibnizOperator

variable {n : ℤ} {V : Y.left.Opens} {v : differentialOperatorsOn Y V} {hv : IsVectorField v}

/-- There is at most one such operator. -/
theorem app_eq (D D' : ValueLeibnizOperator u n v hv) (W : Y.left.Opens) (h : W ≤ V)
    (t : Γ(T.X n, W)) : D.app W h t = D'.app W h t :=
  eq_of_values hu D.app D'.app D.res D'.res
    (fun W h a t => by rw [D.leibniz, D'.leibniz, add_sub_add_left_eq_sub, smul_sub])
    (fun U W hV hU x _ => by rw [D.value, D'.value]) W h t

end ValueLeibnizOperator

omit hu

variable (u) in
/-- The values with their derivatives. -/
def valueJet (n : ℤ) {V : Y.left.Opens} {v : differentialOperatorsOn Y V} (hv : IsVectorField v)
    (U : X.left.Opens) (x : SectionTuple K U) : Γ(jet (T.X n) hv, f.left ⁻¹ᵁ U) :=
  jetPair hv _ ((T.X n).res inf_le_right (u.app U x n))
    (multilinearDeriv u inf_le_right (hv.restrict inf_le_left) x n)

variable {n : ℤ} {V : Y.left.Opens} {v : differentialOperatorsOn Y V} (hv : IsVectorField v)

theorem valueJet_map_smul (U : X.left.Opens) (x : SectionTuple K U) (a : ι) (m : ℤ)
    (r : Γ(X.left, U)) (s : Γ(((forgetActionComplex X).obj (K a)).X m, U)) :
    valueJet u n hv U (Function.update x a ⟨m, r • s⟩) =
      f.left.app U r • valueJet u n hv U (Function.update x a ⟨m, s⟩) := by
  refine jet_ext hv ?_ ?_
  · rw [valueJet, valueJet, jetFst_smul, jetFst_pair, jetFst_pair, u.map_smul]
    exact FlatConnection.res_smul' _ _ _
  · rw [valueJet, valueJet, jetSnd_smul, jetSnd_pair, jetSnd_pair, jetFst_pair]
    exact (multilinearDeriv_map_smul u _ _ x a m r s n).trans (add_comm _ _)

theorem valueJet_map_add (U : X.left.Opens) (x : SectionTuple K U) (a : ι) (m : ℤ)
    (s t : Γ(((forgetActionComplex X).obj (K a)).X m, U)) :
    valueJet u n hv U (Function.update x a ⟨m, s + t⟩) =
      valueJet u n hv U (Function.update x a ⟨m, s⟩) +
        valueJet u n hv U (Function.update x a ⟨m, t⟩) := by
  refine jet_ext hv ?_ ?_
  · simp only [valueJet, map_add, jetFst_pair]
    rw [u.map_add]
    exact map_add ((T.X n).presheaf.map (homOfLE inf_le_right).op).hom _ _
  · simp only [valueJet, map_add, jetSnd_pair]
    exact multilinearDeriv_map_add u _ _ x a m s t n

theorem valueJet_restrict {U U' : X.left.Opens} (h : U ≤ U') (x : SectionTuple K U') :
    (jet (T.X n) hv).res (f.left.preimage_mono h) (valueJet u n hv U' x) =
      valueJet u n hv U fun a => (x a).restrict (homOfLE h) := by
  refine jet_ext hv ?_ ?_
  · rw [valueJet, valueJet, jetFst_res, jetFst_pair, jetFst_pair, res_res,
      show u.app U (fun a => (x a).restrict (homOfLE h)) n = _ from
        (u.naturality (homOfLE h) x n).symm]
    exact (res_res _ _ _).symm
  · rw [valueJet, valueJet, jetSnd_res, jetSnd_pair, jetSnd_pair, res_multilinearDeriv,
      multilinearDeriv_restrict u h]
    rfl

theorem valueJet_eq_zero (U : X.left.Opens) (x : SectionTuple K U) (h : ∑ a, (x a).1 ≠ n) :
    valueJet u n hv U x = 0 :=
  jet_ext hv
    ((jetFst_pair ..).trans ((congrArg _ (u.app_eq_zero U x n h)).trans
      ((map_zero ((T.X n).presheaf.map (homOfLE inf_le_right).op).hom).trans (map_zero _).symm)))
    ((jetSnd_pair ..).trans ((multilinearDeriv_eq_zero u _ _ x n h).trans (map_zero _).symm))

include hu

/-- There is such an operator. -/
theorem nonempty_valueLeibnizOperator (n : ℤ) {V : Y.left.Opens} (v : differentialOperatorsOn Y V)
    (hv : IsVectorField v) : Nonempty (ValueLeibnizOperator u n v hv) := by
  let φ : DegreeMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a))
      (jet (T.X n) hv) n :=
    { app := valueJet u n hv
      app_eq_zero := valueJet_eq_zero hv
      map_add := valueJet_map_add hv
      map_smul := valueJet_map_smul hv
      naturality := fun h x => valueJet_restrict hv h x }
  obtain ⟨H, hH, -⟩ := hu n _ φ
  have hfst : H ≫ jetProj (T.X n) hv = extendUnit V (T.X n) := hu.hom_ext fun U x _ => by
    apply (extendEquiv V (T.X n) _).injective
    rw [Hom.comp_app, ConcreteCategory.comp_apply, extendEquiv_jetProj, extendEquiv_unit, hH]
    exact jetFst_pair ..
  have hval : ∀ (W : Y.left.Opens) (t : Γ(T.X n, W)),
      jetFst hv W (H.app W t) = (T.X n).res inf_le_right t := fun W t => by
    rw [← extendEquiv_jetProj, ← ConcreteCategory.comp_apply, ← Hom.comp_app, hfst,
      extendEquiv_unit]
  refine ⟨⟨fun W h => (((T.X n).presheaf.map (homOfLE (le_inf h le_rfl : W ≤ V ⊓ W)).op).hom.comp
    (jetSnd hv W)).comp (H.app W).hom, fun {W W'} h h' t => ?_, fun W h a t => ?_,
    fun U W hV hU x => ?_⟩⟩
  · change (T.X n).res _ (jetSnd hv W' (H.app W' ((T.X n).res h' t))) =
      (T.X n).res h' ((T.X n).res _ (jetSnd hv W (H.app W t)))
    rw [← res_app, jetSnd_res, res_res, res_res]
  · change (T.X n).res (le_inf h le_rfl) (jetSnd hv W (H.app W (a • t))) =
      _ + a • (T.X n).res (le_inf h le_rfl) (jetSnd hv W (H.app W t))
    rw [Hom.app_smul, jetSnd_smul, hval]
    refine (map_add ((T.X n).presheaf.map
      (homOfLE (le_inf h le_rfl : W ≤ V ⊓ W)).op).hom _ _).trans ?_
    change (T.X n).res _ (_ • _) + (T.X n).res _ (_ • _) = _
    rw [FlatConnection.res_smul', FlatConnection.res_smul', res_res, res_self, fieldValue,
      v.2.1 ⟨V ⊓ W, inf_le_left⟩ ⟨W, h⟩ (le_inf h le_rfl), restrictSections_restrictSections,
      restrictSections_self, add_comm]
  · change (T.X n).res (le_inf hV le_rfl) (jetSnd hv W (H.app W ((T.X n).res hU (u.app U x n)))) = _
    rw [← res_app, hH, jetSnd_res]
    change (T.X n).res _ ((T.X n).res _ (jetSnd hv _ (valueJet u n hv U x))) = _
    rw [valueJet, jetSnd_pair, res_res, res_multilinearDeriv]
    rfl

/-- The operator along a vector field on an open. -/
def valueLeibnizOperator (n : ℤ) {V : Y.left.Opens} (v : differentialOperatorsOn Y V)
    (hv : IsVectorField v) : ValueLeibnizOperator u n v hv :=
  (nonempty_valueLeibnizOperator hu n v hv).some

omit hu in
/-- The coordinate sum of a derivative, differentiated again. -/
theorem ValueLeibnizOperator.app_coordinateSum {n : ℤ} {V W : Y.left.Opens}
    {v : differentialOperatorsOn Y V} {hv : IsVectorField v} (D : ValueLeibnizOperator u n v hv)
    (hW : W ≤ V) (w : differentialOperatorsOn Y W) {U : X.left.Opens} (hU : IsAffineOpen U)
    {d : ℕ} (cs : CoordinateSystem k Γ(X.left, U) (Fin d)) (h : W ≤ f.left ⁻¹ᵁ U)
    (x : SectionTuple K U) :
    D.app W hW (coordinateSum u hU cs h w x n) =
      leibnizSum u h ((restrictOperators Y hW v) * w) x n (fun _ => cs.coord)
          (fun a i => operatorSMul ((K a).X (x a).1) (coordinateField hU cs i) (x a).2) +
        ∑ b, ∑ i, ∑ a, ∑ j, (w.1 ⟨W, le_rfl⟩ (f.left.appLE U W h (cs.coord i)) *
            v.1 ⟨W, hW⟩ (f.left.appLE U W h (cs.coord j))) •
          (T.X n).res h (u.app U (Function.update
            (Function.update x b (operateSection (coordinateField hU cs i) (x b))) a
            (operateSection (coordinateField hU cs j)
              (Function.update x b (operateSection (coordinateField hU cs i) (x b)) a))) n) := by
  simp only [coordinateSum, leibnizSum, map_sum, D.leibniz, D.value, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) rfl ?_
  rw [multilinearDeriv_eq_leibnizSum u h (hv.restrict hW) _ n (fun _ => cs.coord) _
    fun a => representsDerivative_coordinate _ hU cs _]
  simp only [leibnizSum, Finset.smul_sum, mul_smul]
  rfl

/-- The derivative along a commutator is the commutator of the derivatives. -/
theorem valueLeibnizOperator_commutator (n : ℤ) {V : Y.left.Opens}
    {v w : differentialOperatorsOn Y V} (hv : IsVectorField v) (hw : IsVectorField w)
    (t : Γ(T.X n, V)) :
    (valueLeibnizOperator hu n v hv).app V le_rfl
          ((valueLeibnizOperator hu n w hw).app V le_rfl t) -
        (valueLeibnizOperator hu n w hw).app V le_rfl
          ((valueLeibnizOperator hu n v hv).app V le_rfl t) =
      (valueLeibnizOperator hu n (v * w - w * v) (hv.commutator hw)).app V le_rfl t := by
  let Dv := valueLeibnizOperator hu n v hv
  let Dw := valueLeibnizOperator hu n w hw
  let Dc := valueLeibnizOperator hu n (v * w - w * v) (hv.commutator hw)
  change Dv.app V le_rfl (Dw.app V le_rfl t) - Dw.app V le_rfl (Dv.app V le_rfl t) =
    Dc.app V le_rfl t
  clear_value Dv Dw Dc
  have sub_res : ∀ {W W' : Y.left.Opens} (h' : W' ≤ W) (s s' : Γ(T.X n, W)),
      (T.X n).res h' (s - s') = (T.X n).res h' s - (T.X n).res h' s' := fun h' =>
    map_sub ((T.X n).presheaf.map (homOfLE h').op).hom
  refine eq_of_values hu
    (fun W h => (Dv.app W h).comp (Dw.app W h) - (Dw.app W h).comp (Dv.app W h)) Dc.app
    (fun {W W'} h h' t => by
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply]
      rw [sub_res, ← Dv.res h h', ← Dw.res h h', ← Dw.res h h', ← Dv.res h h'])
    Dc.res (fun W h a t => ?_) (fun U W hV hU x _ => ?_) V le_rfl t
  · simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, Dv.leibniz, Dw.leibniz, Dc.leibniz,
      map_add, show (v * w - w * v).1 ⟨W, h⟩ a =
        v.1 ⟨W, h⟩ (w.1 ⟨W, h⟩ a) - w.1 ⟨W, h⟩ (v.1 ⟨W, h⟩ a) from rfl]
    module
  · simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply]
    refine ext_preimage_coordinates f hU fun U₂ hle hU₂ d cs W' hW h' => ?_
    rw [Dw.value, Dv.value, Dc.value, sub_res]
    refine ((congrArg₂ (· - ·) (Dv.res hV hW (multilinearDeriv u hU (hw.restrict hV) x n)).symm
      (Dw.res hV hW (multilinearDeriv u hU (hv.restrict hV) x n)).symm).trans
        ((congrArg₂ (· - ·) (congrArg (Dv.app W' (hW.trans hV))
          (res_multilinearDeriv_eq_coordinateSum u hU (hw.restrict hV) x n hle hU₂ cs hW h'))
          (congrArg (Dw.app W' (hW.trans hV))
          (res_multilinearDeriv_eq_coordinateSum u hU (hv.restrict hV) x n hle hU₂ cs hW h'))).trans
        (congrArg₂ (· - ·) (Dv.app_coordinateSum (hW.trans hV) _ hU₂ cs h' _)
          (Dw.app_coordinateSum (hW.trans hV) _ hU₂ cs h' _)))).trans (Eq.trans ?_
        (res_multilinearDeriv_eq_coordinateSum u hU ((hv.commutator hw).restrict hV) x n hle hU₂ cs
          hW h').symm)
    let y : SectionTuple K U₂ := fun a => (x a).restrict (homOfLE hle)
    let P := fun i => coordinateField hU₂ cs i
    have hsymm : ∀ b i a j,
        Function.update (Function.update y b (operateSection (P i) (y b))) a
            (operateSection (P j) (Function.update y b (operateSection (P i) (y b)) a)) =
          Function.update (Function.update y a (operateSection (P j) (y a))) b
            (operateSection (P i) (Function.update y a (operateSection (P j) (y a)) b)) := by
      intro b i a j
      rcases eq_or_ne a b with rfl | hab
      · simp only [Function.update_self, Function.update_idem]
        refine congrArg (Function.update y a) (Sigma.ext rfl (heq_of_eq ?_))
        exact (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U₂)) (P j) (P i)
          (show DSections ((K a).X (y a).1) U₂ from (y a).2)).symm.trans ((congrArg
            (fun Q : differentialOperatorsOn X U₂ => operatorSMul ((K a).X (y a).1) Q (y a).2)
            (coordinateField_commute hU₂ cs j i)).trans
              (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U₂)) _ _ _))
      · rw [Function.update_of_ne hab, Function.update_of_ne hab.symm,
          Function.update_comm hab.symm]
    have hswap : ∀ v' w' : Fin d → Γ(Y.left, W'),
        (∑ b, ∑ i, ∑ a, ∑ j, (w' i * v' j) • (T.X n).res h' (u.app U₂
          (Function.update (Function.update y b (operateSection (P i) (y b))) a
            (operateSection (P j) (Function.update y b (operateSection (P i) (y b)) a))) n)) =
          ∑ b, ∑ i, ∑ a, ∑ j, (v' i * w' j) • (T.X n).res h' (u.app U₂
            (Function.update (Function.update y b (operateSection (P i) (y b))) a
              (operateSection (P j) (Function.update y b (operateSection (P i) (y b)) a))) n) := by
      intro v' w'
      simp only [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv
        (⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1),
          fun _ => rfl, fun _ => rfl⟩ : ι × Fin d × ι × Fin d ≃ ι × Fin d × ι × Fin d) _ _
        fun p => by rw [hsymm p.1 p.2.1 p.2.2.1 p.2.2.2, mul_comm]; rfl
    let cv : Fin d → Γ(Y.left, W') := fun i =>
      v.1 ⟨W', hW.trans hV⟩ (f.left.appLE U₂ W' h' (cs.coord i))
    let cw : Fin d → Γ(Y.left, W') := fun i =>
      w.1 ⟨W', hW.trans hV⟩ (f.left.appLE U₂ W' h' (cs.coord i))
    refine (congrArg₂ (· - ·) rfl (congrArg₂ (· + ·) rfl (hswap cw cv))).trans
      ((add_sub_add_right_eq_sub _ _ _).trans ?_)
    simp only [coordinateSum, leibnizSum, ← Finset.sum_sub_distrib, ← sub_smul]
    rfl

/-- The connection on a term of the target. -/
def inverseImageConnection (n : ℤ) : FlatConnection (T.X n) where
  app W v hv := (valueLeibnizOperator hu n v hv).app W le_rfl
  res {W W'} h v hv t := by
    let D := valueLeibnizOperator hu n v hv
    let D' : ValueLeibnizOperator u n (restrictOperators Y h v) (hv.restrict h) :=
      ⟨fun W'' h'' => D.app W'' (h''.trans h), fun h'' h₃ t => D.res (h''.trans h) h₃ t,
        fun W'' h'' a t => D.leibniz W'' (h''.trans h) a t,
        fun U W'' h'' hU x => D.value U W'' (h''.trans h) hU x⟩
    exact (D.res le_rfl h t).symm.trans
      (D'.app_eq hu (valueLeibnizOperator hu n _ (hv.restrict h)) W' le_rfl _)
  app_add {W v w} hv hw t := by
    let D := valueLeibnizOperator hu n v hv
    let E := valueLeibnizOperator hu n w hw
    let D' : ValueLeibnizOperator u n (v + w) (hv.add hw) :=
      ⟨fun W' h => D.app W' h + E.app W' h,
        fun h h' t => by
          rw [AddMonoidHom.add_apply, D.res h h', E.res h h']
          exact (map_add ((T.X n).presheaf.map (homOfLE h').op).hom _ _).symm,
        fun W' h a t => by
          rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, D.leibniz, E.leibniz,
            show (v + w).1 ⟨W', h⟩ a = v.1 ⟨W', h⟩ a + w.1 ⟨W', h⟩ a from rfl]
          module,
        fun U W' h hU x => by
          rw [AddMonoidHom.add_apply, D.value, E.value]
          exact (multilinearDeriv_add_field u hU (hv.restrict h) (hw.restrict h) x n).symm⟩
    exact (valueLeibnizOperator hu n _ (hv.add hw)).app_eq hu D' W le_rfl t
  app_mulOn {W} c {v} hv t := by
    let D := valueLeibnizOperator hu n v hv
    let D' : ValueLeibnizOperator u n (mulOn Y W c * v) (hv.mulOn_mul c) :=
      ⟨fun W' h => AddMonoidHom.mk' (fun t => restrictSections Y h c • D.app W' h t)
          fun s t => by rw [map_add, smul_add],
        fun {W₁ W₂} h h' t => by
          rw [AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply, D.res h h',
            FlatConnection.res_smul', restrictSections_restrictSections],
        fun W' h a t => by
          simp only [AddMonoidHom.mk'_apply]
          rw [D.leibniz,
            show (mulOn Y W c * v).1 ⟨W', h⟩ a = restrictSections Y h c * v.1 ⟨W', h⟩ a from rfl]
          module,
        fun U W' h hU x => by
          rw [AddMonoidHom.mk'_apply, D.value, ← multilinearDeriv_mulOn_field u hU _
            (hv.restrict h) x n]
          congr 1
          rw [map_mul]
          congr 1
          exact Subtype.ext (funext fun V => LinearMap.ext fun r => by
            change restrictSections Y V.2 (restrictSections Y h c) * r =
              restrictSections Y _ c * r
            rw [restrictSections_restrictSections])⟩
    refine ((valueLeibnizOperator hu n _ (hv.mulOn_mul c)).app_eq hu D' W le_rfl t).trans ?_
    change restrictSections Y le_rfl c • D.app W le_rfl t = _
    rw [restrictSections_self]
  leibniz {W v} hv a t := (valueLeibnizOperator hu n v hv).leibniz W le_rfl a t
  flat hv hw t := valueLeibnizOperator_commutator hu n hv hw t

/-- The connection differentiates values by the Leibniz rule. -/
theorem inverseImageConnection_value (n : ℤ) {U : X.left.Opens} {W : Y.left.Opens}
    (hU : W ≤ f.left ⁻¹ᵁ U) {v : differentialOperatorsOn Y W} (hv : IsVectorField v)
    (x : SectionTuple K U) :
    (inverseImageConnection hu n).app W v hv ((T.X n).res hU (u.app U x n)) =
      multilinearDeriv u hU hv x n :=
  (valueLeibnizOperator hu n v hv).value U W le_rfl hU x

omit hu in
/-- The derivative commutes with the differentials. -/
theorem map_multilinearDeriv {U : X.left.Opens} {W : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U)
    {v : differentialOperatorsOn Y W} (hv : IsVectorField v) (x : SectionTuple K U) (n : ℤ) :
    (T.d n (n + 1)).app W (multilinearDeriv u h hv x n) =
      ∑ a, (∑ b ∈ Finset.univ.filter (· < a), (x b).1).negOnePow •
        multilinearDeriv u h hv (Function.update x a (x a).differential) (n + 1) := by
  refine ext_preimage_coordinates f h fun U₂ hle hU₂ d cs W' hW h' => ?_
  let y : SectionTuple K U₂ := fun a => (x a).restrict (homOfLE hle)
  let P := fun i => coordinateField hU₂ cs i
  let c : Fin d → Γ(Y.left, W') := fun i =>
    (restrictOperators Y hW v).1 ⟨W', le_rfl⟩ (f.left.appLE U₂ W' h' (cs.coord i))
  have hdiff : ∀ a (i : Fin d) (z : GradedSection ((forgetActionComplex X).obj (K a)) U₂),
      (operateSection (P i) z).differential = operateSection (P i) z.differential := fun a i z =>
    Sigma.ext rfl (heq_of_eq ((((K a).d z.1 (z.1 + 1)).val.app (op U₂)).hom.map_smul
      (show (differentialOperatorSheaf X).obj.obj (op U₂) from P i) z.2))
  have hval : ∀ b i, (T.d n (n + 1)).app W'
      ((T.X n).res h' (u.app U₂ (Function.update y b (operateSection (P i) (y b))) n)) =
        ∑ a, (∑ e ∈ Finset.univ.filter (· < a), (x e).1).negOnePow •
          (T.X (n + 1)).res h' (u.app U₂ (Function.update (Function.update y a (y a).differential) b
            (operateSection (P i) (Function.update y a (y a).differential b))) (n + 1)) := by
    intro b i
    rw [← res_app, u.leibniz]
    refine (map_sum ((T.X (n + 1)).presheaf.map (homOfLE h').op).hom _ _).trans
      (Finset.sum_congr rfl fun a _ => ?_)
    rw [Units.smul_def, Units.smul_def, map_zsmul]
    congr 1
    · exact congrArg (fun z => ((Int.negOnePow z : ℤˣ) : ℤ)) (Finset.sum_congr rfl fun e _ =>
        Function.apply_update (fun k (s : GradedSection ((forgetActionComplex X).obj (K k)) U₂) =>
          s.1) y b _ e |>.trans (congrFun (Function.update_eq_self b fun k => (y k).1) e))
    · refine congrArg (fun z => (T.X (n + 1)).res h' (u.app U₂ z (n + 1))) ?_
      rcases eq_or_ne a b with rfl | hab
      · simp only [Function.update_self, Function.update_idem, hdiff]
      · rw [Function.update_of_ne hab, Function.update_of_ne hab.symm,
          Function.update_comm hab.symm]
  rw [res_app, res_multilinearDeriv_eq_coordinateSum u h hv x n hle hU₂ cs hW h']
  refine Eq.trans ?_ (map_sum ((T.X (n + 1)).presheaf.map (homOfLE hW).op).hom _ _).symm
  calc
    _ = ∑ b, ∑ i, c i • ∑ a, (∑ e ∈ Finset.univ.filter (· < a), (x e).1).negOnePow •
        (T.X (n + 1)).res h' (u.app U₂ (Function.update (Function.update y a (y a).differential) b
          (operateSection (P i) (Function.update y a (y a).differential b))) (n + 1)) := by
      simp only [coordinateSum, leibnizSum, map_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
      exact (Hom.app_smul _ _ _).trans (congrArg (c i • ·) (hval b i))
    _ = ∑ a, (∑ e ∈ Finset.univ.filter (· < a), (x e).1).negOnePow •
        coordinateSum u hU₂ cs h' (restrictOperators Y hW v)
          (Function.update y a (y a).differential) (n + 1) := by
      simp only [coordinateSum, leibnizSum, Finset.smul_sum]
      rw [Finset.sum_comm (γ := ι)]
      refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_))
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    _ = _ := Finset.sum_congr rfl fun a _ => by
      rw [Units.smul_def, Units.smul_def, map_zsmul]
      congr 1
      refine Eq.trans ?_ (res_multilinearDeriv_eq_coordinateSum u h hv _ (n + 1) hle hU₂ cs hW
        h').symm
      refine congrArg (coordinateSum u hU₂ cs h' _ · (n + 1)) (funext fun b => ?_)
      rw [Function.apply_update (fun b (s : GradedSection ((forgetActionComplex X).obj (K b)) U) =>
        s.restrict (homOfLE hle)) x a _ b, Scheme.DegreeMultilinearMap.differential_restrict]

/-- The differentials are horizontal. -/
theorem map_inverseImageConnection (n : ℤ) (W : Y.left.Opens) (v : differentialOperatorsOn Y W)
    (hv : IsVectorField v) (t : Γ(T.X n, W)) :
    (T.d n (n + 1)).app W ((inverseImageConnection hu n).app W v hv t) =
      (inverseImageConnection hu (n + 1)).app W v hv ((T.d n (n + 1)).app W t) := by
  let D := valueLeibnizOperator hu n v hv
  let D' := valueLeibnizOperator hu (n + 1) v hv
  refine eq_of_values hu (fun W' h => ((T.d n (n + 1)).app W').hom.comp (D.app W' h))
    (fun W' h => (D'.app W' h).comp ((T.d n (n + 1)).app W').hom)
    (fun h h' t => ?_) (fun h h' t => ?_) (fun W' h a t => ?_) (fun U W' hV hU x _ => ?_)
    W le_rfl t
  · change (T.d n (n + 1)).app _ (D.app _ _ _) = _
    rw [D.res h h', ← res_app]
    rfl
  · change D'.app _ _ ((T.d n (n + 1)).app _ _) = _
    rw [← res_app, D'.res h h']
    rfl
  · simp only [AddMonoidHom.comp_apply, D.leibniz, map_add]
    erw [Hom.app_smul, Hom.app_smul, Hom.app_smul, D'.leibniz]
    module
  · change (T.d n (n + 1)).app W' (D.app W' hV _) = D'.app W' hV ((T.d n (n + 1)).app W' _)
    rw [D.value, map_multilinearDeriv hU (hv.restrict hV), ← res_app, u.leibniz]
    symm
    refine (congrArg _ (map_sum ((T.X (n + 1)).presheaf.map (homOfLE hU).op).hom _ _)).trans
      ((map_sum _ _ _).trans (Finset.sum_congr rfl fun a _ => ?_))
    rw [Units.smul_def, Units.smul_def, map_zsmul]
    exact (map_zsmul _ _ _).trans (congrArg _ (D'.value U W' hV hU _))

end SatakeTheory.RankOne.DerivedGeometry
