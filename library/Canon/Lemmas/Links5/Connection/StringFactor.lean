import Canon.Lemmas.Links5.Connection.Compactness
import Canon.Lemmas.Links5.Connection.Hyperfinite
import Canon.Lemmas.VonNeumann.FactorTypes
import Canon.Published5.ConnectionProduct

/-!
# The string algebra of a graph is a factor

The operators in the centre of the string algebra are endomorphisms of the bimodule of the trivial
connection, so they come from flat fields. The graph is connected, so a flat field of the trivial
connection is a number. If the norm of the graph is larger than one, the number of strings of one
length grows without bound, so the algebra has infinite dimension and is a factor of type II₁.

## Main results

* `Links5.isFactor_stringAlgebra`: the string algebra is a factor.
* `Links5.isTypeIIOne_stringAlgebra`: it has type II₁ if the norm of the graph exceeds one.
-/

open CategoryTheory VonNeumannAlgebra

noncomputable section

namespace Links5

open Published5 PointedGraph PathSystem

variable (L : PointedGraph)

variable {L} in
/-- A flat field of the trivial connection is a number. -/
theorem exists_eq_smul_one (u : FlatField (Connection.one L) (Connection.one L)) :
    ∃ c : ℂ, u.val = c • fun _ _ => 1 := by
  have hs (x z : L.Vertex) : Subsingleton ((Connection.one L).Edge x z) :=
    inferInstanceAs (Subsingleton (PLift (x = z)))
  let e (x : L.Vertex) : (Connection.one L).Edge x x := ⟨rfl⟩
  have h : ∀ x, u.val x x (e x) (e x) = u.val L.base L.base (e _) (e _) := fun x => by
    induction L.connected x with
    | refl => rfl
    | @tail y z _ h ih =>
      obtain ⟨k⟩ := h
      have h1 := u.flat k (e y) (e z) k
      have h2 : (Connection.one L).val k (e y) (e z) k = 1 := if_pos rfl
      rw [Fintype.sum_subsingleton _ (e y), Fintype.sum_subsingleton _ (e z), h2, one_mul,
        mul_one] at h1
      exact h1.symm.trans ih
  refine ⟨u.val L.base L.base (e _) (e _), funext fun x => funext fun z =>
    Matrix.ext fun m m' => ?_⟩
  obtain rfl : x = z := m.down
  rw [(hs x x).elim m (e x), (hs x x).elim m' (e x)]
  exact (h x).trans ((mul_one _).symm.trans (congrArg (_ * ·) (Matrix.one_apply_eq (e x)).symm))

/-- **The string algebra of a graph is a factor.** -/
theorem isFactor_stringAlgebra : L.stringAlgebra.IsFactor := by
  refine isFactor_iff_isFactorB.2 fun z hz hz' => ?_
  let T : L.standardForm.toBimodule ⟶ L.standardForm.toBimodule :=
    { toCLM := z
      comp_left := fun x => (mem_commutant_iff.1 hz' x x.2).symm
      comp_right := fun y => L.standardForm.toBimodule.left_right_comm ⟨z, hz⟩ y }
  let i := Connection.unitIso L
  obtain ⟨u, hu⟩ := bijective_toHom.2 (i.inv ≫ T ≫ i.hom)
  obtain ⟨c, hc⟩ := exists_eq_smul_one u
  have h1 : u.toIntertwiner = c • PathSystem.id _ :=
    Subtype.ext <| funext fun n => funext fun w => by
      change whisker (L.Path n) u.val w = c • 1
      rw [hc, whisker_smul, whisker_one]
  have h2 : toCLM u.toIntertwiner = c • 1 := by rw [h1, map_smul, toCLM_id]
  have h3 : T = i.hom ≫ u.toHom ≫ i.inv := by rw [hu]; simp
  have h4 : z = i.inv.toCLM ∘L (toCLM u.toIntertwiner ∘L i.hom.toCLM) :=
    congrArg Bimodule.Hom.toCLM h3
  rw [h4, h2]
  exact ⟨c, ContinuousLinearMap.ext fun v => (i.inv.toCLM.map_smul c (i.hom.toCLM v)).trans
    (congrArg (c • ·) (DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM i.hom_inv_id) v))⟩

theorem not_finiteDimensional_stringAlgebra (h : 1 < L.norm) :
    ¬ FiniteDimensional ℂ L.stringAlgebra.toStarSubalgebra := fun hfin => by
  let f : L.stringAlgebra.toStarSubalgebra →ₗ[ℂ] L.paths.Space :=
    { toFun x := x.1 L.vacuum
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h1 (n : ℕ) : LinearMap.range (ofLevel L.paths n) ≤ LinearMap.range f := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, rfl, ha⟩ := exists_intertwiner n x
    exact ⟨⟨toCLM a, toCLM_mem a⟩, (toCLM_vacuum a).trans (ofLevel_eq_vector ha).symm⟩
  have h2 (n : ℕ) : ∑ w, Fintype.card (L.Path n w) ^ 2 ≤
      Module.finrank ℂ (LinearMap.range f) := by
    have h3 := Submodule.finrank_mono (h1 n)
    rw [LinearMap.finrank_range_of_inj (injective_ofLevel L n), Module.finrank_pi_fintype] at h3
    refine (Finset.sum_congr rfl fun w _ => ?_).trans_le h3
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((∑ w, L.weight w) * Module.finrank ℂ (LinearMap.range f)) h
  refine hn.not_ge ?_
  rw [← sum_weight_mul_card_path, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (L.weight_pos w).le
  exact (Nat.le_self_pow two_ne_zero _).trans ((Finset.single_le_sum
    (f := fun w => Fintype.card (L.Path n w) ^ 2) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ w)).trans (h2 n))

theorem separableSpace : TopologicalSpace.SeparableSpace L.paths.Space := by
  have h := WeakClosure.isSeparable_closure_iUnion
    (fun n => LinearMap.range (ofLevel L.paths n)) fun n => inferInstance
  refine TopologicalSpace.isSeparable_univ_iff.1 (h.mono fun v _ => ?_)
  refine closure_mono ?_ ((dense_range_vector L.paths) v)
  rintro _ ⟨x, rfl⟩
  obtain ⟨n, hn⟩ := (eventually_startsAt x).exists
  exact Set.mem_iUnion.2 ⟨n, x.1 n, ofLevel_eq_vector hn⟩

/-- **The string algebra of a graph with norm larger than one is a factor of type II₁.** -/
theorem isTypeIIOne_stringAlgebra (h : 1 < L.norm) : L.stringAlgebra.IsTypeIIOne :=
  let ⟨τ, hτ, _⟩ := exists_isTracialState_of_traceVector (M := L.stringAlgebra) L.vacuum
    (norm_vacuum L) inner_vacuum_apply_comm fun _ => (isCyclicSeparating L).eq_zero
  isTypeIIOne_iff.2 ⟨separableSpace L, isFactor_stringAlgebra L,
    not_finiteDimensional_stringAlgebra L h, τ, hτ⟩

end Links5
