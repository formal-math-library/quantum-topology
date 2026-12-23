/-
Irreducible representations carried along one diagonal exchange or re-indexing.
-/
import Canon.Lemmas.QuantumTeichmuller.Shadow.FlipIrreducible
import Canon.Lemmas.FareySet.FlipUnique

/-!
# One step of a representation of the polynomial core

A representation `ρ'` of the Chekhov–Fock algebra of `T'` is compatible with `ρ` of that of `T`
when the value along `ρ` of the image of every element is its image under `ρ'`.  For irreducible
representations at a root of unity of odd order on a finite-dimensional space this relation
composes and is determined by `ρ`.  Along a diagonal exchange or a re-indexing an irreducible
representation has a compatible irreducible representation, compatible with it in both
directions, with the shadow given by the coordinate change at `q = 1` (Bonahon–Liu, Lemmas 25
and 29).

## Main results

* `FareySet.IdealTriangulation.IsCoordinateChange.takesValue_trans`: composition.
* `FareySet.IdealTriangulation.IsCoordinateChange.exists_step_flip`: a diagonal exchange.
* `FareySet.IdealTriangulation.IsCoordinateChange.exists_step_reindex`: a re-indexing.
-/

open CentralFractionEval Skein Skein.QuantumTorus

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T T' T'' : IdealTriangulation G p cusp ι} {i : ι} {k : Type*} [Field k] {κ : kˣ}
  {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra k κ ≃ₐ[k] T.InnerFractionAlgebra k κ}
  {N : ℕ} {x x' : ι → k}

section Relation

variable {B : Type*} [Ring B] [Algebra k B]

/-- A representation is compatible with itself. -/
theorem IsCoordinateChange.takesValue_refl (hΘ : IsCoordinateChange κ Θ)
    (ρ : T.InnerChekhovFock k κ →ₐ[k] B) (a : T.InnerChekhovFock k κ) :
    TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) ρ
      (Θ T T (toFractionField κ T.edgeFormInner a)) (ρ a) := by
  erw [hΘ.1]
  exact takesValue_self _ ρ a

variable [Nontrivial B] {ρ : T.InnerChekhovFock k κ →ₐ[k] B}
  {ρ' σ : T'.InnerChekhovFock k κ →ₐ[k] B} {ρ'' : T''.InnerChekhovFock k κ →ₐ[k] B}

/-- Compatibility of representations composes. -/
theorem IsCoordinateChange.takesValue_trans (hΘ : IsCoordinateChange κ Θ)
    (hρ : HasCentralDenominators ρ)
    (h1 : ∀ a, TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) ρ
      (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ' a))
    (h2 : ∀ a, TakesValue (K := T'.InnerFractionAlgebra k κ) (toFractionField κ T'.edgeFormInner) ρ'
      (Θ T' T'' (toFractionField κ T''.edgeFormInner a)) (ρ'' a))
    (a : T''.InnerChekhovFock k κ) :
    TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) ρ
      (Θ T T'' (toFractionField κ T''.edgeFormInner a)) (ρ'' a) := by
  erw [hΘ.2.1 T T' T'']
  exact (h2 a).map toFractionField_injective hρ (Θ T T').toAlgHom (s := Set.univ)
    (Algebra.adjoin_univ k _) fun b _ => h1 b

omit [Nontrivial B] [DecidableEq ι] in
/-- A compatible representation is determined. -/
theorem IsCoordinateChange.eq_of_takesValue
    (h1 : ∀ a, TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) ρ
      (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ' a))
    (h2 : ∀ a, TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) ρ
      (Θ T T' (toFractionField κ T'.edgeFormInner a)) (σ a)) : ρ' = σ :=
  AlgHom.ext fun a => (h1 a).unique toFractionField_injective (h2 a)

end Relation

section Step

variable [IsAlgClosed k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Nontrivial V]

omit [DecidableEq ι] in
/-- An irreducible representation at a root of unity has enough central denominators. -/
theorem hasCentralDenominators_of_irreducible (hκN : (κ : k) ^ N = 1) (hN : Odd N)
    (ρ : T.InnerChekhovFock k κ →ₐ[k] Module.End k V)
    (hρ : ∀ W : Submodule k V, (∀ a, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤) :
    HasCentralDenominators ρ := by
  have : Fintype {j : ι // T.IsInnerEdge j} := Fintype.ofFinite _
  have hfin : IsOfFinOrder κ :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN.pos, Units.ext (by simpa using hκN)⟩
  have : AddGroup.FG ({j : ι // T.IsInnerEdge j} → ℤ) :=
    Module.Finite.iff_addGroup_fg.1 inferInstance
  have := finite_quotient_centralExponents (ω := T.edgeFormInner) hfin
  exact hasCentralDenominators_end ρ hρ

omit [FiniteDimensional k V] [Nontrivial V] [IsAlgClosed k] [DecidableEq ι] in
/-- Irreducibility passes to a representation with a larger image. -/
theorem irreducible_of_range_le {ρ : T.InnerChekhovFock k κ →ₐ[k] Module.End k V}
    {ρ' : T'.InnerChekhovFock k κ →ₐ[k] Module.End k V} (hle : ρ.range ≤ ρ'.range)
    (hρ : ∀ W : Submodule k V, (∀ a, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ W : Submodule k V, (∀ a, ∀ v ∈ W, ρ' a v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  refine fun W hW => hρ W fun a v hv => ?_
  obtain ⟨b, hb⟩ := hle (AlgHom.mem_range_self ρ a)
  rw [← hb]
  exact hW b v hv

/-- **One diagonal exchange.** An irreducible representation with shadow `x` has an irreducible
representation on the other triangulation, compatible with it in both directions, whose shadow
is the numbers `x'` obtained from `x` by the coordinate change at `q = 1`. -/
theorem IsCoordinateChange.exists_step_flip (hΘ : IsCoordinateChange κ Θ)
    (hκ : IsPrimitiveRoot ((κ : k) ^ 2) N) (hκN : (κ : k) ^ N = 1) (hN : Odd N)
    (hf : T.IsFlip T' i) {ρ : T.InnerChekhovFock k κ →ₐ[k] Module.End k V}
    (hρ : ∀ W : Submodule k V, (∀ a, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hx : ∀ (h : ι) (hh : T.IsInnerEdge h), ρ (InnerChekhovFock.gen κ T h hh) ^ N = x h • 1)
    (hx0 : ∀ h, T.IsInnerEdge h → x h ≠ 0) (hx0' : ∀ h, T'.IsInnerEdge h → x' h ≠ 0)
    (hu : 1 + x i ≠ 0) (hxi : x' i = (x i)⁻¹)
    (hxh : ∀ h, T.IsInnerEdge h → h ≠ i →
      x' h * (1 + (x i)⁻¹) ^ T.cornerCount i h = x h * (1 + x i) ^ T.cornerCount h i) :
    ∃ ρ' : T'.InnerChekhovFock k κ →ₐ[k] Module.End k V,
      (∀ W : Submodule k V, (∀ a, ∀ v ∈ W, ρ' a v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ (h : ι) (hh : T'.IsInnerEdge h),
        ρ' (InnerChekhovFock.gen κ T' h hh) ^ N = x' h • 1) ∧
      (∀ a, TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) ρ
        (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ' a)) ∧
      ∀ a, TakesValue (K := T'.InnerFractionAlgebra k κ) (toFractionField κ T'.edgeFormInner) ρ'
        (Θ T' T (toFractionField κ T.edgeFormInner a)) (ρ a) := by
  have := T.isFareyAction
  have hcd := hasCentralDenominators_of_irreducible hκN hN ρ hρ
  obtain ⟨⟨ρ', hρ', -⟩, hshadow⟩ :=
    hΘ.existsUnique_flip_compatible hκ hκN hN hf hcd hx hx0 hu hxi hxh
  have hsh := hshadow ρ' hρ'
  have hi : T.IsInnerEdge i := hf.isInnerEdge
  have hi' : T'.IsInnerEdge i := hf.symm.isInnerEdge
  have hu0 := hx0 i hi
  have hu1 : 1 + x' i ≠ 0 := by
    rw [hxi]
    intro h0
    apply hu
    have : x i * (1 + (x i)⁻¹) = 0 := by rw [h0, mul_zero]
    rwa [mul_add, mul_one, mul_inv_cancel₀ hu0, add_comm] at this
  have hirr := irreducible_of_range_le
    (hΘ.range_le_of_flip hκ hκN hN hf hρ' hi' (hsh i hi') (hx0' i hi') hu1) hρ
  have hcd' := hasCentralDenominators_of_irreducible hκN hN ρ' hirr
  refine ⟨ρ', hirr, hsh, hρ', ?_⟩
  obtain ⟨⟨σ, hσ, -⟩, -⟩ := hΘ.existsUnique_flip_compatible hκ hκN hN hf.symm (x' := x) hcd' hsh
    hx0' hu1 (by rw [hxi, inv_inv]) fun h hh hne => by
      rw [hf.cornerCount_left, hf.cornerCount_right, hxi, inv_inv]
      exact (hxh h ((hf.isInnerEdge_iff h).2 hh) hne).symm
  have hcomp := hΘ.takesValue_trans hcd hρ' hσ
  have hσρ : σ = ρ := IsCoordinateChange.eq_of_takesValue hcomp (hΘ.takesValue_refl ρ)
  rw [← hσρ]
  exact hσ

/-- **One re-indexing.** An irreducible representation has an irreducible representation of the
re-indexed triangulation, compatible with it in both directions, with the re-indexed shadow. -/
theorem IsCoordinateChange.exists_step_reindex (hΘ : IsCoordinateChange κ Θ)
    (hκN : (κ : k) ^ N = 1) (hN : Odd N) (α : Equiv.Perm ι) (hT' : T' = T.reindex α)
    {ρ : T.InnerChekhovFock k κ →ₐ[k] Module.End k V}
    (hρ : ∀ W : Submodule k V, (∀ a, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hx : ∀ (h : ι) (hh : T.IsInnerEdge h), ρ (InnerChekhovFock.gen κ T h hh) ^ N = x h • 1)
    (hxh : ∀ h, T'.IsInnerEdge h → x' h = x (α h)) :
    ∃ ρ' : T'.InnerChekhovFock k κ →ₐ[k] Module.End k V,
      (∀ W : Submodule k V, (∀ a, ∀ v ∈ W, ρ' a v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ (h : ι) (hh : T'.IsInnerEdge h),
        ρ' (InnerChekhovFock.gen κ T' h hh) ^ N = x' h • 1) ∧
      (∀ a, TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) ρ
        (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ' a)) ∧
      ∀ a, TakesValue (K := T'.InnerFractionAlgebra k κ) (toFractionField κ T'.edgeFormInner) ρ'
        (Θ T' T (toFractionField κ T.edgeFormInner a)) (ρ a) := by
  subst hT'
  have hcd := hasCentralDenominators_of_irreducible hκN hN ρ hρ
  have : Fintype {j : ι // (T.reindex α).IsInnerEdge j} := Fintype.ofFinite _
  have : Fintype {j : ι // T.IsInnerEdge j} := Fintype.ofFinite _
  have hmem : ∀ j : {j : ι // (T.reindex α).IsInnerEdge j}, T.IsInnerEdge (α j.1) :=
    fun j => (isInnerEdge_reindex_iff T α j.1).1 j.2
  have hunit : ∀ j : {j : ι // (T.reindex α).IsInnerEdge j},
      IsUnit (ρ (InnerChekhovFock.gen κ T (α j.1) (hmem j))) := fun j => (isUnit_e _).map ρ
  have hgen : ∀ (h : ι) (hh : T.IsInnerEdge (α h)) (hh' : (T.reindex α).IsInnerEdge h),
      Θ T (T.reindex α) (toFractionField κ (T.reindex α).edgeFormInner
        (InnerChekhovFock.gen κ (T.reindex α) h hh')) =
        toFractionField κ T.edgeFormInner (InnerChekhovFock.gen κ T (α h) hh) :=
    fun h hh hh' => hΘ.2.2.1 T α h hh hh'
  obtain ⟨ρ', hρ', -⟩ := existsUnique_algHom_takesValue (j' := toFractionField κ _)
    (fun a b => (T.reindex α).edgeFormInner_swap a b) toFractionField_injective hcd
    (Θ T (T.reindex α)).toAlgHom (fun j => (hunit j).unit) fun j => by
      have := takesValue_self (K := T.InnerFractionAlgebra k κ)
        (toFractionField κ T.edgeFormInner) ρ (InnerChekhovFock.gen κ T (α j.1) (hmem j))
      exact (hgen j.1 (hmem j) j.2).symm ▸ this
  have hval : ∀ (h : ι) (hh : T.IsInnerEdge (α h)) (hh' : (T.reindex α).IsInnerEdge h),
      ρ' (InnerChekhovFock.gen κ (T.reindex α) h hh') =
        ρ (InnerChekhovFock.gen κ T (α h) hh) := by
    intro h hh hh'
    have h1 := hρ' (InnerChekhovFock.gen κ (T.reindex α) h hh')
    exact h1.unique toFractionField_injective ((hgen h hh hh').symm ▸
      takesValue_self (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) ρ _)
  have hpre : ∀ l : {j : ι // T.IsInnerEdge j}, (T.reindex α).IsInnerEdge (α.symm l.1) :=
    fun l => (isInnerEdge_reindex_iff T α _).2 (by rw [Equiv.apply_symm_apply]; exact l.2)
  have hback : ∀ l : {j : ι // T.IsInnerEdge j},
      ρ (e κ T.edgeFormInner (Pi.single l 1)) =
          ρ' (InnerChekhovFock.gen κ (T.reindex α) (α.symm l.1) (hpre l)) ∧
        Θ (T.reindex α) T (toFractionField κ T.edgeFormInner (e κ T.edgeFormInner
          (Pi.single l 1))) = toFractionField κ (T.reindex α).edgeFormInner
            (InnerChekhovFock.gen κ (T.reindex α) (α.symm l.1) (hpre l)) := by
    rintro ⟨l, hl⟩
    obtain ⟨h, rfl⟩ := α.surjective l
    have hl' : (T.reindex α).IsInnerEdge h := (isInnerEdge_reindex_iff T α h).2 hl
    simp only [Equiv.symm_apply_apply]
    refine ⟨(hval h hl hl').symm, ?_⟩
    have h1 := congrArg (Θ (T.reindex α) T) (hgen h hl hl')
    exact h1.symm.trans (hΘ.apply_apply _ _ _)
  have hirr := irreducible_of_range_le (range_le_of_forall_single ρ _ fun l => by
    rw [(hback l).1]
    exact AlgHom.mem_range_self _ _) hρ
  have hcd' := hasCentralDenominators_of_irreducible hκN hN ρ' hirr
  refine ⟨ρ', hirr, fun h hh => ?_, hρ', ?_⟩
  · rw [hval h ((isInnerEdge_reindex_iff T α h).1 hh) hh, hx, hxh h hh]
  · refine takesValue_map_of_forall_single (j' := toFractionField κ T.edgeFormInner)
      toFractionField_injective hcd' (Θ (T.reindex α) T).toAlgHom ρ fun l => ?_
    obtain ⟨h1, h2⟩ := hback l
    rw [h1]
    exact h2.symm ▸ takesValue_self (K := (T.reindex α).InnerFractionAlgebra k κ)
      (toFractionField κ (T.reindex α).edgeFormInner) ρ' _

end Step

end IdealTriangulation

end FareySet
