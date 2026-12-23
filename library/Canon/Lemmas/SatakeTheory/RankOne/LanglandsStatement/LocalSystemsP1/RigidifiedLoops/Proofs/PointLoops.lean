import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AffineStack.Proofs.PolynomialPointLoops
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.Proofs.ShiftedCoefficients

/-!
# Loops of the maps out of a smooth algebra at a rational point

Let `H` be smooth over a field of characteristic zero with a rational point.  The space of maps
out of the resolution of `H` into an ordinary algebra has constant edges, so a loop in the maps
into `C ⊕ N[j]` at the point stays in the fibre at the point, whose equivalent model on
coordinates has constant edges for `j ≥ 2`: the loops at the point are connected.

## Main results

* `DerivedGeometry.injective_source_mapsUnderForms_ofAlgebra`: maps into an ordinary algebra have
  constant edges.
* `DerivedGeometry.subsingleton_π₀_loops_resolutionPointMap`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat CommDGAlgCat LanglandsStatement.FormalLine
  SatakeTheory.RankOne.LanglandsStatement.FormalLine

noncomputable section

namespace SatakeTheory.RankOne.HigherCat

open _root_.HigherCat

/-- Connectedness of loops passes to a space into which a map catches all loops. -/
theorem subsingleton_π₀_loops_of_forall_factor {F M : SSet.{u}} (i : F ⟶ M) (z : Δ[0] ⟶ F)
    {y : Δ[0] ⟶ M} (hy : z ≫ i = y)
    (hi : ∀ P : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ M, pathSpace.incl Δ[0] 0 ≫ P = y →
      pathSpace.incl Δ[0] 1 ≫ P = y →
      ∃ Q : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ F, Q ≫ i = P ∧ pathSpace.incl Δ[0] 0 ≫ Q = z ∧
        pathSpace.incl Δ[0] 1 ≫ Q = z)
    (h : Subsingleton (SSet.π₀ (hoPullback z z))) :
    Subsingleton (SSet.π₀ (hoPullback y y)) := by
  have hpt : ∀ a : (Δ[0] : SSet.{u}) ⟶ Δ[0], a = 𝟙 _ :=
    fun a => SSet.stdSimplex.isTerminalObj₀.hom_ext a _
  let g : hoPullback z z ⟶ hoPullback y y := hoPullback.map (𝟙 _) (𝟙 _) i
    (hy.trans (Category.id_comp y).symm) (hy.trans (Category.id_comp y).symm)
  refine (Function.Surjective.subsingleton (f := SSet.mapπ₀ g) fun c => ?_)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  let φ := SSet.yonedaEquiv.symm x
  let P := MonoidalClosed.uncurry (φ ≫ hoPullback.path y y)
  have hP₀ : pathSpace.incl Δ[0] 0 ≫ P = y := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀, ← Category.assoc,
      hpt (φ ≫ _), Category.id_comp]
  have hP₁ : pathSpace.incl Δ[0] 1 ≫ P = y := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, ← Category.assoc,
      hpt (φ ≫ _), Category.id_comp]
  obtain ⟨Q, hQ, hQ₀, hQ₁⟩ := hi P hP₀ hP₁
  let ψ : (Δ[0] : SSet.{u}) ⟶ hoPullback z z := hoPullback.mk (𝟙 _) (𝟙 _)
    (MonoidalClosed.curry Q)
    (by rw [Category.id_comp, pathSpace.comp_ev, MonoidalClosed.uncurry_curry, hQ₀])
    (by rw [Category.id_comp, pathSpace.comp_ev, MonoidalClosed.uncurry_curry, hQ₁])
  refine ⟨SSet.π₀.mk (SSet.yonedaEquiv ψ), ?_⟩
  rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp]
  refine congrArg SSet.π₀.mk ((congrArg SSet.yonedaEquiv ?_).trans (Equiv.apply_symm_apply _ x))
  refine hoPullback.hom_ext ((hpt _).trans (hpt _).symm) ((hpt _).trans (hpt _).symm)
    (MonoidalClosed.uncurry_injective ?_)
  simp only [g, ψ, Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc]
  rw [← MonoidalClosed.curry_natural_right, MonoidalClosed.uncurry_curry, hQ]

/-- A map out of the interval times a point is determined by its edge. -/
theorem path_ext_of_injective_source {M : SSet.{u}}
    (hM : Function.Injective (M.δ (n := 0) 1)) {P P' : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ M}
    (h : pathSpace.incl Δ[0] 0 ≫ P = pathSpace.incl Δ[0] 0 ≫ P') : P = P' := by
  let a : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[0] :=
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
  have ha : fst _ _ ≫ a = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp [a]
  have hδ : SSet.stdSimplex.δ (1 : Fin 2) ≫ a = pathSpace.incl Δ[0] 0 := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [a, pathSpace.incl, Category.assoc, lift_fst, Category.comp_id]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.obj₀Equiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    rfl
  rw [← Category.id_comp P, ← Category.id_comp P', ← ha, Category.assoc, Category.assoc]
  refine congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv.injective (hM ?_))
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
    reassoc_of% hδ, reassoc_of% hδ, h]

end SatakeTheory.RankOne.HigherCat

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

section Ordinary

variable {k : Type u} [CommRing k] [Algebra ℚ k] (C : Type u) [CommRing C] [Algebra k C]

omit [Algebra ℚ k] in
/-- An element of positive degree of an ordinary algebra with forms on the interval is zero. -/
theorem eq_zero_of_pos_tensorForms_ofAlgebra {i : ℤ} (hi : 0 < i)
    {y : (formsAlg (CommDGAlgCat.ofAlgebra k C) (op ⦋1⦌)).carrier}
    (hy : y ∈ (formsAlg (CommDGAlgCat.ofAlgebra k C) (op ⦋1⦌)).deg i) : y = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, c, w, hab, hc, hw, rfl⟩ := hx
    by_cases ha : a = 0
    · subst ha
      have hw' : w ∈ PolynomialForm.deg k 1 b := hw
      obtain h0 | ⟨m, hm, -⟩ := PolynomialForm.mem_deg_iff.1 hw'
      · exact (congrArg (CommDGAlgCat.tm c) h0).trans (CommDGAlgCat.tm_zero c)
      · omega
    · exact (congrArg (CommDGAlgCat.tm · w) (eq_zero_of_mem_degreeZeroDeg ha hc)).trans
        (CommDGAlgCat.zero_tm w)
  | zero => rfl
  | add x x' _ _ h h' => exact (congrArg₂ (· + ·) h h').trans (add_zero _)
  | smul r x _ h => exact (congrArg (r • ·) h).trans (smul_zero r)

/-- **Edges of maps into an ordinary algebra are determined by their sources.** -/
theorem injective_source_mapsUnderForms_ofAlgebra {R : CommDGAlgCat.{u} k}
    (hR : ∀ i : ℤ, i < 0 → ∀ x ∈ R.obj.deg i, x = 0) :
    Function.Injective ((mapsUnderForms R (CommDGAlgCat.ofAlgebra k C) :
      SSet.{u}).δ (n := 0) 1) := by
  intro φ ψ h
  let A := CommDGAlgCat.ofAlgebra k C
  let E := mapsUnderFormsEquiv R A
  have h' : E (op ⦋1⦌) φ ≫ (tensorForms A).map (SimplexCategory.δ 1).op =
      E (op ⦋1⦌) ψ ≫ (tensorForms A).map (SimplexCategory.δ 1).op :=
    ((mapsUnderFormsEquiv_map _ φ).symm.trans (congrArg (E (op ⦋0⦌)) h)).trans
      (mapsUnderFormsEquiv_map _ ψ)
  refine (E (op ⦋1⦌)).injective (ObjectProperty.hom_ext _
    (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_)))
  induction x using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous i x =>
    rcases lt_trichotomy i 0 with hi | hi | hi
    · rw [hR i hi _ x.2, map_zero, map_zero]
    · subst hi
      have hcyc : ∀ F : R ⟶ (tensorForms A).obj (op ⦋1⦌),
          ∃ c, F.hom.toAlgHom x.1 = constForms A (op ⦋1⦌) c := fun F => by
        have hd : ((tensorForms A).obj (op ⦋1⦌)).obj.d (F.hom.toAlgHom x.1) = 0 := by
          rw [← F.hom.map_d, hR (0 - 1) (by omega) _ (R.obj.d_mem x.2), map_zero]
        obtain ⟨c, hc⟩ := (bijective_constCycle_ofAlgebra C (op ⦋1⦌)).2
          ⟨_, F.hom.map_mem x.2, hd⟩
        exact ⟨c.1, (congrArg Subtype.val hc).symm.trans (val_constCycle _ _)⟩
      obtain ⟨a, ha⟩ := hcyc (E _ φ)
      obtain ⟨b, hb⟩ := hcyc (E _ ψ)
      have e : constForms A (op ⦋0⦌) a = constForms A (op ⦋0⦌) b := by
        rw [← formsAlgMap_constForms _ (SimplexCategory.δ 1).op a,
          ← formsAlgMap_constForms _ (SimplexCategory.δ 1).op b, ← ha, ← hb]
        exact congrArg (fun f : _ ⟶ (tensorForms A).obj (op ⦋0⦌) => f.hom.toAlgHom x.1) h'
      exact ha.trans ((congrArg _ (injective_constForms _ _ e)).trans hb.symm)
    · exact (eq_zero_of_pos_tensorForms_ofAlgebra C hi
        ((E _ φ).hom.map_mem x.2)).trans
          (eq_zero_of_pos_tensorForms_ofAlgebra C hi ((E _ ψ).hom.map_mem x.2)).symm

end Ordinary

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [Algebra k H]

variable (εH : H →ₐ[k] k) (C N : Type u) [CommRing C] [Algebra k C] [AddCommGroup N] [Module k N]
  [Module C N] [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N] {j : ℤ}

/-- **Loops at a rational point of the maps out of a smooth algebra into a shifted extension are
connected.** -/
theorem subsingleton_π₀_loops_resolutionPointMap [Algebra.Smooth k H] (hj : 2 ≤ j) :
    let y : (Δ[0] : SSet.{u + 1}) ⟶ SSet.uliftFunctor.{u + 1, u}.obj
        (mapsUnderForms (semifreeResolution (ofAlgebra k H)) (squareZeroShift k C N j) :
          SSet.{u}) :=
      SSet.const ⟨homVertex (resolutionPointMap εH (squareZeroShift k C N j))⟩
    Subsingleton (SSet.π₀ (HigherCat.hoPullback y y)) := by
  classical
  intro y
  let p := squareZeroShiftFst k C N j
  let R := semifreeResolution (ofAlgebra k H)
  let u₀ := resolutionPointMap εH (ofAlgebra k C)
  let F : SSet.{u} := (fibre (mapsPostcomp R p) (homVertex u₀) : SSet.{u})
  let U := SSet.uliftFunctor.{u + 1, u}
  let i : U.obj F ⟶ U.obj (mapsUnderForms R (squareZeroShift k C N j) : SSet.{u}) :=
    U.map (fibre (mapsPostcomp R p) (homVertex u₀)).ι
  have hmem : homVertex (resolutionPointMap εH (squareZeroShift k C N j)) ∈
      (fibre (mapsPostcomp R p) (homVertex u₀)).obj (op ⦋0⦌) :=
    (mem_fibre_homVertex p u₀ _).2 (by
      refine (congrArg (· ≫ _) ((mapsUnderFormsEquiv R _ _).apply_symm_apply _)).trans ?_
      rw [Category.assoc, constants_tensorFormsHom, ← Category.assoc, resolutionPointMap_comp])
  let z : (Δ[0] : SSet.{u + 1}) ⟶ U.obj F := SSet.const ⟨⟨_, hmem⟩⟩
  refine HigherCat.subsingleton_π₀_loops_of_forall_factor i z (SSet.const_comp _ _)
    (fun P hP₀ hP₁ => ?_) ?_
  · have hzy : z ≫ i = y := SSet.const_comp _ _
    have hP : P ≫ U.map (mapsPostcomp R p) =
        (SSet.const ⟨homVertex u₀⟩ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[0] ⟶
          U.obj (mapsUnderForms R (ofAlgebra k C) : SSet.{u})) := by
      refine HigherCat.path_ext_of_injective_source (fun a b h => ULift.ext _ _
        (injective_source_mapsUnderForms_ofAlgebra C (fun m hm x hx =>
          eq_zero_of_neg_resolution H hm hx) (congrArg ULift.down h))) ?_
      rw [reassoc_of% hP₀]
      refine Eq.trans ?_ (SSet.comp_const _ _).symm
      refine (SSet.const_comp _ _).trans (congrArg SSet.const (ULift.ext _ _ ?_))
      refine (mapsUnderFormsEquiv R _ _).injective
        ((mapsUnderFormsEquiv_postcomp p _ _).trans ?_)
      refine (congrArg (· ≫ _) ((mapsUnderFormsEquiv R _ _).apply_symm_apply _)).trans ?_
      rw [Category.assoc, constants_tensorFormsHom, ← Category.assoc, resolutionPointMap_comp]
      exact ((mapsUnderFormsEquiv R _ _).apply_symm_apply _).symm
    have hrange : ∀ d x, (P.app d x).down ∈ (fibre (mapsPostcomp R p) (homVertex u₀)).obj d :=
      fun d x => by
        show (mapsPostcomp R p).app d (P.app d x).down ∈
          (SSet.Subcomplex.ofSimplex (homVertex u₀)).obj d
        refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
          ⟨SimplexCategory.const _ _ 0, Eq.symm ?_⟩
        exact congrArg (fun F => (F.app d x).down) hP
    let Q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[0] ⟶ U.obj F :=
      { app := fun d => ↾fun x => ⟨⟨(P.app d x).down, hrange d x⟩⟩
        naturality := fun d d' θ => by
          ext x
          exact ULift.ext _ _
            (Subtype.ext (congrArg ULift.down (NatTrans.naturality_apply P θ x))) }
    have hQ : Q ≫ i = P := rfl
    have : Mono i := by
      refine (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun a b h => ?_
      exact ULift.ext _ _ (Subtype.ext (congrArg ULift.down h))
    refine ⟨Q, hQ, ?_, ?_⟩
    all_goals rw [← cancel_mono i, Category.assoc, hQ, hzy]
    · exact hP₀
    · exact hP₁
  · obtain ⟨n, f, b, hb⟩ := exists_cotangentLifts εH
    obtain ⟨q, hq⟩ := exists_coordinateMap (k := k) fun m => (f m : H)
    let u₁ := q ≫ u₀
    let G : SSet.{u} :=
      (fibre (mapsPostcomp (polynomialDGAlgebra k n).1 p) (homVertex u₁) : SSet.{u})
    have := kanComplex_fibre_mapsPostcomp (p := p) (isSemifree_semifreeResolution _)
      (surjective_squareZeroShiftFst C N) (homVertex u₀)
    have : SSet.KanComplex G := kanComplex_fibre_mapsPostcomp (p := p)
      (polynomialDGAlgebra k n).2 (surjective_squareZeroShiftFst C N) (homVertex u₁)
    have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
    have hG : Function.Injective (G.δ (n := 0) 1) := fun φ ψ _ => by
      refine eq_of_variableValue _ _ q fun m => ?_
      have h0 : ∀ χ : G _⦋1⦌, variableValue p u₀ q χ m = 0 := fun χ => by
        have hmem : variableValue p u₀ q χ m ∈ kernelForms p (op ⦋1⦌) := by
          refine mem_kernelCycles.2 ⟨(mem_zeroCycles_of_hom (fibreHom χ)
            (MvPolynomial.X m : MvPolynomial (Fin n) k)).1, (mem_zeroCycles_of_hom (fibreHom χ)
            (MvPolynomial.X m : MvPolynomial (Fin n) k)).2, ?_⟩
          refine (congrArg (fun g : (polynomialDGAlgebra k n).1 ⟶ _ =>
            g.hom.toAlgHom (MvPolynomial.X m : MvPolynomial (Fin n) k)) (fibreHom_comp χ)).trans ?_
          exact (congrArg (constants _ _).hom.toAlgHom
            (resolutionPointMap_coordinate f q hq _ m)).trans (map_zero _)
        exact congrArg Subtype.val (kernelForms_squareZeroShift_eq_zero C N 1 (by omega) ⟨_, hmem⟩)
      exact (h0 φ).trans (h0 ψ).symm
    have hq' := isWeakEquivalence_fibrePrecomp_squareZeroShift C N j εH f b
      hb q hq
    let q' : U.obj F ⟶ U.obj G := U.map (fibrePrecomp p u₀ q)
    have hq'' : HigherCat.IsWeakEquivalence q' :=
      (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 ((SSet.Ulift.isWeakEquivalence_map_iff _).2
        ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 hq'))
    have : SSet.KanComplex (U.obj F) := (SSet.Ulift.kanComplex_iff _).2 inferInstance
    have : SSet.KanComplex (U.obj G) := (SSet.Ulift.kanComplex_iff _).2 inferInstance
    have := HigherCat.subsingleton_π₀_loops_of_injective_source (M := U.obj G)
      (fun a b h => ULift.ext _ _ (hG (congrArg ULift.down h))) (z ≫ q')
    exact (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (HigherCat.isWeakEquivalence_id Δ[0]) (HigherCat.isWeakEquivalence_id Δ[0]) hq''
      (Category.id_comp (z ≫ q')).symm
      (Category.id_comp (z ≫ q')).symm).bijective_mapπ₀.1.subsingleton

end SatakeTheory.RankOne.DerivedGeometry

end
