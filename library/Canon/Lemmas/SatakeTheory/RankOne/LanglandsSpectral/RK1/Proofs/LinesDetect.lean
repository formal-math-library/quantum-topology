import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.GeneratorOrder

/-!
# The weight lines detect the representations

In the derived category of representations of a group with functions `k[X]` an object is presented
by its cohomology, a graded representation, which is the sum of its weights.  So it is zero as
soon as it receives no non-zero map from a line of each weight in each degree, for instance from the
tensor products of trivial representations with weight lines.

## Main results

* `LanglandsSpectral.RK1.isZero_of_forall_line`: the statement.
* `LanglandsSpectral.RK1.isZero_of_forall_tensor_weightLine`: the case of tensor products.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry
open DerivedGeometry.ComoduleTuple SatakeTheory.RankOne.DerivedGeometry.ComoduleTuple
  DerivedGeometry.ComoduleComplex DerivedGeometry.Koszul
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne

variable {k : Type u} [Field k] {X : Type} [AddCommMonoid X]

/-- A one-dimensional complex of vector spaces in a chosen degree. -/
theorem exists_line_deg (k : Type u) [Field k] (n : ℤ) :
    ∃ M : ComoduleComplex k k, M.diff = 0 ∧ (∀ m, m ≠ n → M.deg m = ⊥) ∧
      ∃ v ∈ M.deg n, v ≠ 0 := by
  have hd : IsMatrixData (k := k) (fun _ : Fin 1 => n) (fun _ _ => (1 : k)) 0 :=
    { comatrix := ⟨fun i j => by simp, fun i j => by simp [Subsingleton.elim i j]⟩
      coeff_degree := fun _ _ _ => rfl
      diff_degree := fun i j h => (h rfl).elim
      diff_sq := Matrix.zero_mul _
      diff_comm := fun l j => by simp }
  refine ⟨ofMatrixData hd, map_zero Matrix.toLin', fun m hm => ?_, Pi.single 0 1,
    single_mem_familyDegree _ 0, fun h => one_ne_zero (α := k)
      ((Pi.single_eq_same (M := fun _ => k) (0 : Fin 1) 1).symm.trans
        (congrFun (show (Pi.single 0 1 : Fin 1 → k) = 0 from h) 0))⟩
  refine (Submodule.eq_bot_iff _).2 fun x hx => funext fun i => ?_
  exact mem_familyDegree.1 hx i (Ne.symm hm)

/-- A trivial representation has coaction by the zero weight. -/
theorem coact_restrict_unit (M₀ : ComoduleComplex k k) (v : M₀.toComod.carrier) :
    (M₀.restrict (Bialgebra.unitBialgHom k (AddMonoidAlgebra k X))).toComod.coact v =
      v ⊗ₜ[k] AddMonoidAlgebra.single (0 : X) (1 : k) := by
  refine (congrArg (_ : M₀.toComod.carrier ⊗[k] k →ₗ[k] _) (coact_eq_tmul_one M₀.toComod v)).trans
    ((LinearMap.lTensor_tmul _ _ _ _).trans ?_)
  exact congrArg (v ⊗ₜ[k] ·) (map_one (Bialgebra.unitBialgHom k (AddMonoidAlgebra k X)))

/-- **The tensor product of a trivial line in degree `n` and a weight line**: it has weight `χ`
alone, no differential, and is not zero in degree `n`. -/
theorem tensor_line (M₀ : ComoduleComplex k k) {n : ℤ} (hd : M₀.diff = 0)
    (hdeg : ∀ m, m ≠ n → M₀.deg m = ⊥) (hne : ∃ v ∈ M₀.deg n, v ≠ 0)
    {N : ComoduleComplex k (AddMonoidAlgebra k X)} {χ : X} (hN : N.IsWeightLine χ) :
    let T := ComoduleComplex.tensor
      ![M₀.restrict (Bialgebra.unitBialgHom k (AddMonoidAlgebra k X)), N]
      (Koszul.fibre (FinPtd.fold.{u} 2) (0 : Fin 1))
    T.diff = 0 ∧ (∀ t : T.toComod.carrier,
      T.toComod.coact t = t ⊗ₜ[k] AddMonoidAlgebra.single χ (1 : k)) ∧
      ∃ w ∈ T.deg n, w ≠ 0 := by
  intro T
  let M : Fin 2 → ComoduleComplex k (AddMonoidAlgebra k X) :=
    ![M₀.restrict (Bialgebra.unitBialgHom k (AddMonoidAlgebra k X)), N]
  let S := Koszul.fibre (FinPtd.fold.{u} 2) (0 : Fin 1)
  have hS : S = Finset.univ := LanglandsStatement.fibre_fold_eq_univ 2
  let wt : Fin 2 → X := ![0, χ]
  let dg : Fin 2 → ℤ := ![n, 0]
  have hc : ∀ a (v : (M a).toComod.carrier),
      (M a).toComod.coact v = v ⊗ₜ[k] AddMonoidAlgebra.single (wt a) (1 : k) := fun a v => by
    fin_cases a
    · exact coact_restrict_unit M₀ v
    · obtain ⟨-, w, -, -, hs, hw⟩ := id hN
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hs.ge (Submodule.mem_top (x := v)))
      change N.toComod.coact v = v ⊗ₜ[k] AddMonoidAlgebra.single χ (1 : k)
      rw [← hr, map_smul, hw, TensorProduct.smul_tmul']
      rfl
  have hbot : ∀ a m, m ≠ dg a → (M a).deg m = ⊥ := fun a m hm => by
    fin_cases a
    · exact hdeg m hm
    · exact hN.deg_eq_bot hm
  refine ⟨diff_tensor_eq_zero fun a _ => ?_, fun t => ?_, ?_⟩
  · fin_cases a
    · exact hd
    · exact hN.1
  · let σ := AddMonoidAlgebra.single χ (1 : k)
    suffices T.toComod.coact = (TensorProduct.mk k T.toComod.carrier _).flip σ from
      LinearMap.congr_fun this t
    refine tensor_hom_ext M S fun d v => ?_
    erw [(isEquivariant_iff _).1 (isEquivariant_tensorMap M S)]
    have hp : (fun a : {a // a ∈ S} => ((M a).piece (d a)).coact (v a)) =
        fun a => v a ⊗ₜ[k] AddMonoidAlgebra.single (wt a.1) (1 : k) := funext fun a => by
      refine (M a.1).injective_rTensor_subtype _ ?_
      rw [rTensor_subtype_piece_coact, hc]
      rfl
    erw [hp, DerivedGeometry.evalTensor_tmul]
    refine congrArg (DerivedGeometry.evalAt (tensorMap M S) d v ⊗ₜ[k] ·) ?_
    rw [Finset.prod_coe_sort S fun a => AddMonoidAlgebra.single (wt a) (1 : k),
      AddMonoidAlgebra.prod_single, Finset.prod_const_one, hS, Fin.sum_univ_two]
    exact congrArg (AddMonoidAlgebra.single · (1 : k)) (zero_add χ)
  · have hi : ∀ a, Nonempty (Σ m, (M a).IndexIn m) := fun a => by
      have : Nontrivial (M a).toComod.carrier := by
        fin_cases a
        · obtain ⟨v, -, hv⟩ := hne
          exact ⟨v, 0, hv⟩
        · obtain ⟨-, v, -, hv, -⟩ := id hN
          exact ⟨v, 0, hv⟩
      exact (M a).adaptedBasis.index_nonempty
    obtain ⟨i⟩ : Nonempty (TensorIndex M S) := Classical.nonempty_pi.2 fun a => hi a.1
    have hd' : ∀ a : {a // a ∈ S}, (i a).1 = dg a.1 := fun a => by
      by_contra hne'
      exact ((M a.1).basisIn _).ne_zero (i a).2 (Subtype.ext ((Submodule.mem_bot k).1
        ((hbot a.1 _ hne').le ((M a.1).basisIn _ (i a).2).2)))
    refine ⟨tensorBasis M S i, ?_, (tensorBasis M S).ne_zero i⟩
    have h := toFun_fillTuple_mem (tensorMap M S) (fun a => (i a).1)
      (fun a => (M a.1).basisIn (i a).1 (i a).2)
    have hsum : ∑ a : {a // a ∈ S}, (i a).1 = n := by
      rw [Finset.sum_congr rfl (fun a _ => hd' a), Finset.sum_coe_sort S dg]
      refine (congrArg (fun U : Finset (Fin 2) => ∑ j ∈ U, dg j) hS).trans ?_
      exact (Fin.sum_univ_two _).trans (add_zero n)
    rw [hsum] at h
    rw [tensorBasis_apply]
    exact h

variable {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}}
  {l : nerve (ComoduleTuple k (AddMonoidAlgebra k X)) ⟶ L}

/-- **The lines detect**: an object of the derived category of representations of `k[X]` is zero
when, for every degree and every weight, it receives only zero maps from a complex of this weight
that has no differential and is not zero in this degree. -/
theorem isZero_of_forall_line (h : IsDerivedRepresentationCategory k (AddMonoidAlgebra k X) p l)
    (z : (underlying p : SSet.{u + 1}) _⦋0⦌)
    (hz : ∀ (n : ℤ) (χ : X), ∃ T : ComoduleComplex k (AddMonoidAlgebra k X), T.diff = 0 ∧
      (∀ t : T.toComod.carrier,
        T.toComod.coact t = t ⊗ₜ[k] AddMonoidAlgebra.single χ (1 : k)) ∧
      (∃ w ∈ T.deg n, w ≠ 0) ∧ ∀ a : (underlying p : SSet.{u + 1}) _⦋0⦌,
        a.1 = l.app (op ⦋0⦌) (objectVertex T).1 → Subsingleton (hoObj a ⟶ hoObj z)) :
    IsZero (hoObj z) := by
  have := HasDerivedCategory.standard (Comod.{u, u, u} k (AddMonoidAlgebra k X))
  obtain ⟨M, ⟨-, y, hy, ⟨e₁⟩⟩, hd⟩ := h.exists_isPresentedBy_diff_eq_zero z
  obtain ⟨l₀, h₀, -⟩ := id h
  obtain ⟨G, hG, hloc⟩ := h.exists_isLocalization l₀ h₀
  let F := toCochainFunctor k (AddMonoidAlgebra k X) ⋙ DerivedCategory.Q
  let W := (HomologicalComplex.quasiIso (Comod.{u, u, u} k (AddMonoidAlgebra k X))
    (ComplexShape.up ℤ)).inverseImage (toCochainFunctor k (AddMonoidAlgebra k X))
  have : F.IsLocalization W :=
    IsDerivedRepresentationCategory.isLocalization_toCochainFunctor_comp_Q
  have : G.IsLocalization W := hloc
  let E := Localization.uniq G F W
  let e := Localization.compUniqFunctor G F W
  have hl₀ : ∀ K : ComoduleComplex k (AddMonoidAlgebra k X),
      (l₀.app (op ⦋0⦌) (objectVertex K)).1 = l.app (op ⦋0⦌) (objectVertex K).1 := fun K =>
    congrArg (fun φ : (underlying (ComoduleTuple.proj k _) : SSet.{u + 1}) ⟶ L =>
      φ.app (op ⦋0⦌) (objectVertex K)) h₀
  have hobj : ∀ (K : ComoduleComplex k (AddMonoidAlgebra k X))
      (y : (underlying p : SSet.{u + 1}) _⦋0⦌), y.1 = l.app (op ⦋0⦌) (objectVertex K).1 →
      G.obj (ComoduleTuple.point K) = hoObj y := fun K y hy =>
    (congrArg (fun a => a.left) (hG (𝟙 (ComoduleTuple.point K)))).trans
      (congrArg hoObj (Subtype.ext ((hl₀ K).trans hy.symm)))
  let ψ : ∀ (K : ComoduleComplex k (AddMonoidAlgebra k X))
      (y : (underlying p : SSet.{u + 1}) _⦋0⦌), y.1 = l.app (op ⦋0⦌) (objectVertex K).1 →
      (E.functor.obj (hoObj y) ≅ F.obj (ComoduleTuple.point K)) := fun K y hy =>
    E.functor.mapIso (eqToIso (hobj K y hy).symm) ≪≫ e.app (ComoduleTuple.point K)
  by_cases hM : ∀ n, M.deg n = ⊥
  · refine IsZero.of_full_of_faithful_of_isZero E.functor _ ?_
    refine (?_ : IsZero (F.obj (ComoduleTuple.point M))).of_iso (E.functor.mapIso e₁ ≪≫ ψ M y hy)
    refine DerivedCategory.Q.map_isZero ?_
    rw [IsZero.iff_id_eq_zero]
    refine HomologicalComplex.hom_ext _ _ fun i => Comod.hom_ext (LinearMap.ext fun v => ?_)
    exact Subtype.ext (((Submodule.mem_bot k).1 ((hM (-i)).le v.2)).trans rfl)
  · exfalso
    push Not at hM
    obtain ⟨n, hn⟩ := hM
    obtain ⟨v₀, hv₀⟩ : ∃ v : (M.piece n).carrier, v ≠ 0 := by
      obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
      exact ⟨(⟨v, hv⟩ : M.deg n), fun e => hv' (congrArg Subtype.val e)⟩
    obtain ⟨χ, hχ⟩ : ∃ χ, Comod.weightFamily (M.piece n) v₀ χ ≠ 0 := by
      by_contra hall
      push Not at hall
      refine hv₀ ?_
      rw [← Comod.sum_weightFamily (M.piece n) v₀, show Comod.weightFamily (M.piece n) v₀ = 0
        from Finsupp.ext hall, map_zero]
    let v : (M.piece n).carrier := Comod.weightProj (M.piece n) χ v₀
    have hmem := Comod.weightProj_mem (M.piece n) χ v₀
    have hv : (M.piece n).coact v = v ⊗ₜ[k] AddMonoidAlgebra.single χ (1 : k) :=
      (Comod.mem_weightPart (M.piece n)).1 hmem
    replace hχ : v ≠ 0 := hχ
    -- the line that maps to `v`
    obtain ⟨T, hdT, hcT, ⟨w, hw, hw₀⟩, hT⟩ := hz n χ
    let o := l₀.app (op ⦋0⦌) (objectVertex T)
    have hsub : Subsingleton (hoObj o ⟶ hoObj y) :=
      ((Iso.refl (hoObj o)).homCongr e₁).symm.subsingleton_congr.2 (hT o (hl₀ T))
    -- a functional that does not vanish at `w`
    obtain ⟨φ, hφ⟩ : ∃ φ : T.deg n →ₗ[k] k, φ ⟨w, hw⟩ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw₀ (congrArg Subtype.val ((Module.forall_dual_apply_eq_zero_iff k _).1 hall))
    have hTc : ∀ t : T.deg n,
        (T.piece n).coact t = t ⊗ₜ[k] AddMonoidAlgebra.single χ (1 : k) := fun t => by
      refine T.injective_rTensor_subtype n ?_
      rw [rTensor_subtype_piece_coact, LinearMap.rTensor_tmul]
      exact hcT t.1
    let g : T.piece n ⟶ M.piece n :=
      Comod.ofHom (M := T.piece n) (N := M.piece n) (φ.smulRight v) (LinearMap.ext fun t => by
        change (M.piece n).coact (φ t • v) = (φ.smulRight v).rTensor _ ((T.piece n).coact t)
        rw [map_smul, hv, hTc, LinearMap.rTensor_tmul, LinearMap.smulRight_apply,
          TensorProduct.smul_tmul'])
    have hg : g ≠ 0 := fun e => smul_ne_zero hφ hχ
      (LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap e) ⟨w, hw⟩)
    obtain ⟨g', hg'⟩ : ∃ g' : ∀ m, m = n → (T.piece m ⟶ M.piece m), ∀ m hm, g' m hm ≠ 0 :=
      ⟨fun m hm => eqToHom (congrArg T.piece hm) ≫ g ≫ eqToHom (congrArg M.piece hm.symm),
        fun m hm => by subst hm; simpa using hg⟩
    -- the map of complexes
    classical
    have hzero : ∀ K : ComoduleComplex k (AddMonoidAlgebra k X), K.diff = 0 →
        ∀ a b, K.toCochain.d a b = 0 := fun K hK a b => by
      by_cases hab : a + 1 = b
      · subst hab
        exact Comod.hom_ext (LinearMap.ext fun u => Subtype.ext
          ((K.toCochainVal_d a u).trans (LinearMap.congr_fun hK _)))
      · exact K.toCochain.shape a b hab
    let f : T.toCochain ⟶ M.toCochain :=
      { f := fun i => if hi : -i = n then g' (-i) hi else 0
        comm' := fun a b _ => by rw [hzero T hdT, hzero M hd, comp_zero, zero_comp] }
    have hf : f.f (-n) ≠ 0 := fun e =>
      hg' _ (neg_neg n) ((dif_pos (neg_neg n)).symm.trans e)
    -- it is not zero in the derived category
    let ρ : DerivedCategory.Q.obj T.toCochain ⟶ DerivedCategory.Q.obj M.toCochain :=
      DerivedCategory.Q.map f
    have hρ : ρ = 0 :=
      @Subsingleton.elim _ (((ψ T o (hl₀ T)).homCongr (ψ M y hy)).subsingleton_congr.1
        ((E.functor.asEquivalence.fullyFaithfulFunctor.homEquiv).subsingleton_congr.1 hsub)) ρ 0
    have hh : HomologicalComplex.homologyMap f (-n) = 0 := by
      have h1 := congrArg (fun r => (DerivedCategory.homologyFunctor _ (-n)).map r) hρ
      simp only [Functor.map_zero] at h1
      have h2 := (DerivedCategory.homologyFunctorFactors _ (-n)).hom.naturality f
      simp only [Functor.comp_map, ρ] at h1 h2
      rw [h1, zero_comp] at h2
      exact (cancel_epi ((DerivedCategory.homologyFunctorFactors _ (-n)).app T.toCochain).hom).1
        (h2.symm.trans comp_zero.symm)
    refine hf ?_
    have h4 : HomologicalComplex.cyclesMap f (-n) ≫ M.toCochain.homologyπ (-n) = 0 := by
      rw [← HomologicalComplex.homologyπ_naturality, hh, comp_zero]
    have : IsIso (M.toCochain.homologyπ (-n)) :=
      M.toCochain.isIso_homologyπ _ _ rfl (hzero M hd _ _)
    have : IsIso (T.toCochain.iCycles (-n)) :=
      T.toCochain.isIso_iCycles _ _ rfl (hzero T hdT _ _)
    rw [← cancel_epi (T.toCochain.iCycles (-n)), ← HomologicalComplex.cyclesMap_i,
      (cancel_mono (M.toCochain.homologyπ (-n))).1 (h4.trans zero_comp.symm), zero_comp, comp_zero]

/-- **The weight lines detect**: an object of the derived category of representations of `k[X]`
is zero when it receives only zero maps from the tensor products of trivial representations with
weight lines. -/
theorem isZero_of_forall_tensor_weightLine
    (h : IsDerivedRepresentationCategory k (AddMonoidAlgebra k X) p l)
    (hl : IsSymMonFunctor (ComoduleTuple.proj k (AddMonoidAlgebra k X)) p l)
    (z : (underlying p : SSet.{u + 1}) _⦋0⦌)
    (hz : ∀ (M₀ : ComoduleComplex k k) (N : ComoduleComplex k (AddMonoidAlgebra k X)) (χ : X),
      N.IsWeightLine χ → ∀ a b c : (underlying p : SSet.{u + 1}) _⦋0⦌,
        a.1 = l.app (op ⦋0⦌) (objectVertex
          (M₀.restrict (Bialgebra.unitBialgHom k (AddMonoidAlgebra k X)))).1 →
        b.1 = l.app (op ⦋0⦌) (objectVertex N).1 → IsTensorOf p ![a.1, b.1] c.1 →
        Subsingleton (hoObj c ⟶ hoObj z)) :
    IsZero (hoObj z) := by
  refine isZero_of_forall_line h z fun n χ => ?_
  obtain ⟨M₀, hd₀, hdeg₀, hne₀⟩ := exists_line_deg k n
  obtain ⟨N, hN⟩ := ComoduleComplex.exists_isWeightLine (k := k) χ
  obtain ⟨hdT, hcT, hwT⟩ := tensor_line M₀ hd₀ hdeg₀ hne₀ hN
  obtain ⟨l₀, h₀, -⟩ := id h
  let o := fun K => l₀.app (op ⦋0⦌) (objectVertex K)
  have hl₀ : ∀ K : ComoduleComplex k (AddMonoidAlgebra k X),
      (o K).1 = l.app (op ⦋0⦌) (objectVertex K).1 := fun K =>
    congrArg (fun φ : (underlying (ComoduleTuple.proj k _) : SSet.{u + 1}) ⟶ L =>
      φ.app (op ⦋0⦌) (objectVertex K)) h₀
  refine ⟨_, hdT, hcT, hwT, fun a ha => hz M₀ N χ hN (o _) (o N) a (hl₀ _) (hl₀ N) ?_⟩
  rw [hl₀, hl₀, ha]
  refine (congrArg (fun v => IsTensorOf p v _) (funext fun i => ?_)).mp
    (isTensorOf_app_of_iso hl (M := ![_, N]) (Iso.refl _))
  fin_cases i <;> rfl

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
