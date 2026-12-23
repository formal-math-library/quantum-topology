/-
Irreducible objects of the category `Rep_q(G)` of a connected reductive group.
-/
import Canon.Hopf.Irreducible
import Canon.Lemmas.FloerLinks.Webster.IntegralWeylModule
import Canon.Lemmas.FloerLinks.Webster.WeightBasis
import Canon.Lemmas.QuantumGroup.LusztigRep.LocallyFinite
import Canon.Lemmas.QuantumGroup.LusztigRep.Quotient
import Canon.Lemmas.StatementNotions.SmallHopf.RootWeight
import Canon.Lemmas.Tilting.WeightSeparation

/-!
# Irreducible objects of a highest weight

For every dominant weight there is an object of finite rank of `Rep_q(G)` with a highest vector of
this weight which is irreducible over the quantum group of the root lattice.

## Main results

* `StatementNotions.SmallHopf.exists_maximal`
* `StatementNotions.SmallHopf.exists_irreducible`
-/

open QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The simple coroots separate the root lattice. -/
private theorem eq_zero_of_coroot {c : I → ℤ} (h : ∀ j, G.coroot j (∑ i, c i • G.root i) = 0) :
    c = 0 := by
  refine G.isFiniteType.toWeight_injective (funext fun j => ?_)
  rw [CartanDatum.toWeight_apply, CartanDatum.toWeight_apply]
  refine ((Finset.sum_congr rfl fun i _ => ?_).trans
    ((map_sum (G.coroot j) _ _).symm.trans (h j))).trans (by simp)
  rw [map_zsmul, G.coroot_root, smul_eq_mul]

/-- The weight `y` lies below the weight `x`. -/
private def IsBelow (G : ReductiveDatum I Λ) (x y : Λ) : Prop :=
  ∃ d : I → ℕ, x = y + ∑ i, d i • G.root i

private theorem eq_of_isBelow {x y z : Λ} (hy : IsBelow G x y) (hz : IsBelow G x z)
    (h : ∀ i, G.coroot i y = G.coroot i z) : y = z := by
  obtain ⟨d, hd⟩ := hy
  obtain ⟨e, he⟩ := hz
  have h1 : z - y = ∑ i, ((d i : ℤ) - e i) • G.root i := by
    simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
    rw [sub_eq_sub_iff_add_eq_add]
    exact he.symm.trans (hd.trans (add_comm _ _))
  have h2 := eq_zero_of_coroot (G := G) (c := fun i => (d i : ℤ) - e i) fun j => by
    rw [← h1, map_sub, h, sub_self]
  refine (sub_eq_zero.1 (h1.trans (Finset.sum_eq_zero fun i _ => ?_))).symm
  rw [show (d i : ℤ) - e i = 0 from congrFun h2 i, zero_smul]

private theorem eq_zero_of_isBelow {x : Λ} {i : I} {r : ℕ} (h : IsBelow G x (x + r • G.root i)) :
    r = 0 := by
  classical
  obtain ⟨d, hd⟩ := h
  have h1 : ∑ j, ((d j : ℤ) + if j = i then (r : ℤ) else 0) • G.root j = 0 := by
    simp only [add_smul, Finset.sum_add_distrib, natCast_zsmul, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [add_assoc, left_eq_add] at hd
    rw [add_comm, hd]
  have h2 := congrFun (eq_zero_of_coroot (G := G) fun j => (congrArg (G.coroot j) h1).trans
    (map_zero _)) i
  simp only [if_true, Pi.zero_apply] at h2
  omega

/-- A subspace that is stable under the quantum group of the root lattice contains the components of
its vectors, if all weights lie below one weight. -/
private theorem proj_mem (V : LusztigRep G ℂ q) {x : Λ} (hV : ∀ y, V.weight y ≠ ⊥ → IsBelow G x y)
    {P : Submodule ℂ V.V}
    (hP : ∀ a, ∀ w ∈ P, V.ρ (RestrictedUq.ofRootLattice G.latticeDatum ℂ q a) w ∈ P) (y : Λ)
    {w : V.V} (hw : w ∈ P) : V.proj y w ∈ P := by
  classical
  let S := (V.finite_support_proj w).toFinset
  by_cases hy : V.proj y w = 0
  · rw [hy]
    exact P.zero_mem
  have hS (y : S) : IsBelow G x y := hV y ((Submodule.ne_bot_iff _).2
    ⟨_, V.proj_mem y w, (V.finite_support_proj w).mem_toFinset.1 y.2⟩)
  refine Tilting.mem_of_sum_mem_of_separated P _ (fun j u hu => ?_) _ (fun y z hyz =>
    RestrictedUq.cartanCharacter_separated G.cartan q fun h =>
      hyz (Subtype.ext (eq_of_isBelow (hS y) (hS z) (congrFun h)))) Finset.univ
    (fun y : S => V.proj y w) (fun y _ =>
      (RestrictedUq.mem_weightSpace_iff_cartanOperator _ _ _).1
        (weight_le_weightSpace V y (V.proj_mem y w))) ?_
    ⟨y, (V.finite_support_proj w).mem_toFinset.2 hy⟩ (Finset.mem_univ _)
  · rcases j with i | ⟨i, t⟩ <;> exact hP _ u hu
  · rw [Finset.univ_eq_attach, Finset.sum_attach S fun y => V.proj y w, V.sum_proj_support]
    exact hw

/-- There is an object of finite rank with a given dominant weight, above all its weights. -/
private theorem exists_isBelow (G : ReductiveDatum I Λ) (q : ℂˣ) {x : Λ}
    (hx : ∀ i, 0 ≤ G.coroot i x) : ∃ L : FreeLusztigRep G ℂ q, L.obj.weight x ≠ ⊥ ∧
      ∀ y, L.obj.weight y ≠ ⊥ → IsBelow G x y := by
  classical
  obtain ⟨w, hw⟩ := G.cartan.exists_isLongestWord_iff.2 G.isFiniteType
  let n (i : I) : ℕ := (G.coroot i x).toNat
  have hn (i : I) : G.coroot i x = n i := (Int.toNat_of_nonneg (hx i)).symm
  obtain ⟨N, e, deg, top, -, he, hspan, htop, -⟩ :=
    FloerLinks.Webster.exists_weightBasis G.cartan n G.isFiniteType hw
  refine ⟨⟨FloerLinks.Webster.weylModule G n x hn e deg he hspan ℂ q,
    inferInstanceAs (Module.Finite ℂ (Fin N → ℂ)), inferInstanceAs (Module.Free ℂ (Fin N → ℂ))⟩,
    (Submodule.ne_bot_iff _).2 ⟨Pi.single top 1, ?_, Pi.single_ne_zero_iff.2 one_ne_zero⟩,
    fun y hy => ?_⟩
  · have h := FloerLinks.Webster.specVec_mem_coordDegree G n x e deg he ℂ q
      (IntegrableModule.vector_mem_weightSpace G.cartan n)
    rwa [show IntegrableModule.Carrier.vector G.cartan n = e top from htop.symm,
      FloerLinks.Webster.specVec_basis, Finsupp.sum_zero_index, sub_zero] at h
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hy
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hv0
    have h : FloerLinks.Webster.basisWeight G x deg s = y := by
      by_contra h
      exact hs (hv s h)
    refine ⟨deg s, ?_⟩
    rw [← h, FloerLinks.Webster.basisWeight,
      Finsupp.sum_fintype _ (fun i m => m • G.root i) fun i => zero_nsmul _, sub_add_cancel]

/-- There is an object of finite rank with a given dominant weight, above which no weight lies. -/
theorem exists_maximal (q : ℂˣ) {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) :
    ∃ L : FreeLusztigRep G ℂ q, L.obj.weight x ≠ ⊥ ∧ ∀ i, L.obj.weight (x + G.root i) = ⊥ := by
  obtain ⟨L, hLx, hL⟩ := exists_isBelow G q hx
  refine ⟨L, hLx, fun i => by_contra fun h => one_ne_zero (α := ℕ)
    (eq_zero_of_isBelow (G := G) (x := x) (i := i) ?_)⟩
  rw [one_smul]
  exact hL _ h

/-- **The irreducible object** of a dominant highest weight. -/
theorem exists_irreducible (q : ℂˣ) {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) :
    ∃ (L : FreeLusztigRep G ℂ q) (v : L.obj.V), v ≠ 0 ∧ v ∈ L.obj.weight x ∧
      (∀ i (r : ℕ), r ≠ 0 → L.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i r) v = 0) ∧
      Hopf.IsIrreducibleRep (L.obj.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum ℂ q)) := by
  obtain ⟨L, ⟨hLx, hL⟩, hmin⟩ := (measure fun L : FreeLusztigRep G ℂ q =>
    Module.finrank ℂ L.obj.V).wf.has_min {L | L.obj.weight x ≠ ⊥ ∧
      ∀ y, L.obj.weight y ≠ ⊥ → IsBelow G x y} (exists_isBelow G q hx)
  have : Module.Finite ℂ L.obj.V := L.property.1
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hLx
  refine ⟨L, v, hv0, hv, fun i r hr => ?_, ⟨⟨⟨v, 0, hv0⟩⟩, fun P hP => ?_⟩⟩
  · by_contra h
    exact hr (eq_zero_of_isBelow (hL _ ((Submodule.ne_bot_iff _).2
      ⟨_, L.obj.E_mem i r x v hv, h⟩)))
  have hPg (y : Λ) (w : L.obj.V) (hw : w ∈ P) : L.obj.proj y w ∈ P := proj_mem L.obj hL hP y hw
  have hPρ (a : RestrictedUq G.latticeDatum ℂ q) (w : L.obj.V) (hw : w ∈ P) :
      L.obj.ρ a w ∈ P := by
    refine RestrictedUq.map_mem_of_generators _ _ _ _ _ (fun i r u hu => ?_) (fun i r u hu => ?_)
      (fun μ u hu => ?_) a hw
    · rw [← RestrictedUq.ofRootLattice_E]
      exact hP _ u hu
    · rw [← RestrictedUq.ofRootLattice_F]
      exact hP _ u hu
    · rw [← L.obj.sum_proj_support u, map_sum]
      refine P.sum_mem fun y _ => ?_
      rw [L.obj.K_apply μ y _ (L.obj.proj_mem y u)]
      exact P.smul_mem _ (hPg y u hu)
  by_cases hPx : ∃ w ∈ P, w ∈ L.obj.weight x ∧ w ≠ 0
  · right
    obtain ⟨w, hwP, hw, hw0⟩ := hPx
    have h := hmin ⟨L.obj.restrict P hPρ hPg, inferInstanceAs (Module.Finite ℂ P),
      inferInstanceAs (Module.Free ℂ P)⟩ ⟨(Submodule.ne_bot_iff _).2
        ⟨⟨w, hwP⟩, hw, fun h => hw0 (congrArg Subtype.val h)⟩, fun y hy => ?_⟩
    · exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le P) (not_lt.1 h))
    · obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hy
      exact hL y ((Submodule.ne_bot_iff _).2 ⟨u.1, hu, fun h => hu0 (Subtype.ext h)⟩)
  · left
    have h := hmin ⟨L.obj.quotient P hPρ hPg, inferInstanceAs (Module.Finite ℂ (L.obj.V ⧸ P)),
      inferInstanceAs (Module.Free ℂ (L.obj.V ⧸ P))⟩ ⟨(Submodule.ne_bot_iff _).2
        ⟨P.mkQ v, ⟨v, hv, rfl⟩, fun h => hPx ⟨v, (Submodule.Quotient.mk_eq_zero P).1 h, hv, hv0⟩⟩,
        fun y hy => hL y fun h => hy ?_⟩
    · have h1 := P.finrank_quotient_add_finrank
      have h2 : Module.finrank ℂ L.obj.V ≤ Module.finrank ℂ (L.obj.V ⧸ P) := not_lt.1 h
      exact Submodule.finrank_eq_zero.1 (by omega)
    · exact (congrArg (Submodule.map P.mkQ) h).trans (Submodule.map_bot _)

end StatementNotions.SmallHopf

end
