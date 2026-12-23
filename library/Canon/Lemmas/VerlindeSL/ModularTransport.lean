/-
Modularity of a category embedded fully faithfully in the Verlinde category.
-/
import Canon.Lemmas.TensorCat.FullyFaithfulTransport
import Canon.Lemmas.VerlindeSL.ModularVer
import Canon.Skein.Hecke.RibbonCategory

/-!
# Modularity through a fully faithful functor to the Verlinde category

Let `H` be a fully faithful linear braided functor, preserving the twists, of a linear ribbon
category to the Verlinde category at `q = s`, `l = N + K` with the braiding of `x`, and let the
image of an object `V μ` be the object of the admissible diagram `μ`.  Then the `V μ` are simple,
pairwise not isomorphic and dominating, the empty diagram gives the unit object, duals are rotated
complements, and the matrix of the Hopf pairings is invertible.

## Main results

* `YoungDiagram.finite_admissible`: the admissible diagrams are finite in number.
* `VerlindeSL.Ver.modular_transport`: the list of properties.
-/

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl

universe v u

/-- The diagrams with at most `K` columns and fewer than `N` rows are finite in number. -/
theorem YoungDiagram.finite_admissible (N K : ℕ) : (YoungDiagram.admissible N K).Finite := by
  have h : Function.Injective fun μ : YoungDiagram => μ.cells := fun _ _ h => YoungDiagram.ext h
  refine ((Finset.range N ×ˢ Finset.range K).powerset.finite_toSet.preimage h.injOn).subset
    fun μ hμ => ?_
  rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_powerset]
  rintro ⟨i, j⟩ hc
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  have h1 := YoungDiagram.mem_iff_lt_colLen.1
    (μ.up_left_mem le_rfl (Nat.zero_le j) ((YoungDiagram.mem_cells _).1 hc))
  have h2 := YoungDiagram.mem_iff_lt_rowLen.1
    (μ.up_left_mem (Nat.zero_le i) le_rfl ((YoungDiagram.mem_cells _).1 hc))
  exact ⟨h1.trans hμ.2, h2.trans_le hμ.1⟩

namespace VerlindeSL

/-- An admissible diagram as a reduced diagram of the level `N + K - N`. -/
theorem mem_reduced_of_admissible {N K : ℕ} {μ : YoungDiagram}
    (h : μ ∈ YoungDiagram.admissible N K) : μ.colLen 0 < N ∧ μ.rowLen 0 ≤ N + K - N :=
  ⟨h.2, h.1.trans (Nat.add_sub_cancel_left N K).ge⟩

/-- **Transport of modularity from the Verlinde category.** -/
theorem Ver.modular_transport {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) {x s : ℂˣ}
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) (hc : (x : ℂ) ^ N * (s : ℂ) = 1)
    [hR : RightRigidCategory (Ver s N).1]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (H : C ⥤ (Ver s N).1)
    [H.Additive] [H.Linear ℂ] [H.Full] [H.Faithful] :
    letI := Ver.braided hc
    ∀ [H.Braided], TensorCat.PreservesTwist H θ (Ver.twist hc) →
    ∀ {P : PieriSystem ℂ (Ver.vectorObj s N) (Alc N (N + K)) (Alc.edge N (N + K))},
    P.IsCyclicType N (Alc.colLabel N (N + K) (show N < N + K by omega) le_rfl) →
    (∀ m μ (p : PieriPath (Alc.edge N (N + K)) m μ),
      P.proj m μ p ≫ P.incl m μ p = Ver.wordEnd s N m (alcoveIdem s N (N + K) m μ p)) →
    ∀ (V : YoungDiagram → C),
    (∀ μ (h : μ ∈ YoungDiagram.admissible N K),
      Nonempty (H.obj (V μ) ≅ Ver.reducedObj P ⟨μ, mem_reduced_of_admissible h⟩)) →
    (∀ μ ∈ YoungDiagram.admissible N K, IsSimpleObject ℂ (V μ)) ∧
      (∀ μ ∈ YoungDiagram.admissible N K, ∀ ν ∈ YoungDiagram.admissible N K,
        Nonempty (V μ ≅ V ν) → μ = ν) ∧
      (YoungDiagram.admissible N K).Finite ∧
      TensorCat.Dominates ℂ (fun μ : YoungDiagram.admissible N K => V μ) ∧
      Nonempty (V ⊥ ≅ 𝟙_ C) ∧
      (∀ μ ∈ YoungDiagram.admissible N K,
        μ.rotatedComplement N ∈ YoungDiagram.admissible N K ∧
          Nonempty (((V μ)ᘁ : C) ≅ V (μ.rotatedComplement N))) ∧
      ∀ (Γ : Finset YoungDiagram), (∀ μ, μ ∈ Γ ↔ μ ∈ YoungDiagram.admissible N K) →
        open scoped Classical in
        (Matrix.of fun μ ν : Γ =>
          TensorCat.endScalar ℂ (TensorCat.sPairing θ (V μ.1) (V ν.1))).det ≠ 0 := by
  let _ := Ver.braided hc
  intro _ hθ P hP hidem V hV
  have hnl : N < N + K := by omega
  have hq : (s : ℂ) = ((x : ℂ) ^ N)⁻¹ := eq_inv_of_mul_eq_one_right hc
  have hx' : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K)) := IsPrimitiveRoot.coe_units_iff.2 hx
  have hl : orderOf (s ^ 2) = N + K :=
    orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx' hq
  have hF : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
  have hmod := Ver.isModular_twist hN hnl hx' hq hc hR
  obtain ⟨hsimple, hinj, hdec, hdual⟩ :=
    Ver.reducedObj_spec hN hl hnl hc hR hP hidem
  have hrot : ∀ μ ∈ YoungDiagram.admissible N K,
      μ.rotatedComplement N ∈ YoungDiagram.admissible N K := fun μ hμ =>
    ⟨(YoungDiagram.rotatedComplement_mem hμ.2).2.trans hμ.1,
      (YoungDiagram.rotatedComplement_mem hμ.2).1⟩
  have hmem : ∀ ν : Reduced N (N + K), ν.1 ∈ YoungDiagram.admissible N K := fun ν =>
    ⟨ν.2.2.trans (Nat.add_sub_cancel_left N K).le, ν.2.1⟩
  refine ⟨fun μ hμ => ?_, fun μ hμ ν hν e => ?_, YoungDiagram.finite_admissible N K, ?_, ?_,
    fun μ hμ => ⟨hrot μ hμ, ?_⟩, fun Γ hΓ => ?_⟩
  · have := hsimple ⟨μ, mem_reduced_of_admissible hμ⟩
    exact TensorCat.isSimpleObject_of_map_iso H (hV μ hμ).some
      (TensorCat.IsLocallyFinite.bijective_algebraMap_end ℂ _)
  · obtain ⟨e⟩ := e
    exact congrArg Subtype.val (hinj _ _ ⟨(hV μ hμ).some.symm ≪≫ H.mapIso e ≪≫ (hV ν hν).some⟩)
  · refine TensorCat.dominates_of_fullyFaithful H _ fun Z => ?_
    obtain ⟨m, S, b, ⟨hb⟩, ⟨e⟩⟩ := hdec Z
    have := TensorCat.IsLocallyFinite.hasFiniteBiproducts ℂ (Ver s N).1
    let φ : ∀ i, H.obj (V (S i).1) ≅ Ver.reducedObj P (S i) := fun i =>
      (hV _ (hmem (S i))).some
    exact ⟨m, fun i => ⟨(S i).1, hmem (S i)⟩, Limits.biproduct.bicone _,
      ⟨Limits.biproduct.isBilimit _⟩, ⟨e ≪≫ Limits.biproduct.uniqueUpToIso _ hb ≪≫
        Limits.biproduct.mapIso fun i => (φ i).symm⟩⟩
  · have h : (⊥ : YoungDiagram) ∈ YoungDiagram.admissible N K := by
      have h1 : (⊥ : YoungDiagram).rowLen 0 = 0 := Nat.eq_zero_of_not_pos fun h =>
        YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.2 h)
      have h2 : (⊥ : YoungDiagram).colLen 0 = 0 := Nat.eq_zero_of_not_pos fun h =>
        YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.2 h)
      exact ⟨by omega, by omega⟩
    obtain ⟨e⟩ := Ver.nonempty_reducedObj_iso_unit P ⟨⊥, mem_reduced_of_admissible h⟩ rfl
    exact ⟨H.preimageIso ((hV ⊥ h).some ≪≫ e ≪≫ Functor.Monoidal.εIso H)⟩
  · obtain ⟨ν, hν, ⟨e⟩⟩ := hdual ⟨μ, mem_reduced_of_admissible hμ⟩
    refine TensorCat.nonempty_rightDual_iso_of_map H (hV μ hμ).some
      ⟨e ≪≫ eqToIso (congrArg _ (Subtype.ext hν)) ≪≫ (hV _ (hrot μ hμ)).some.symm⟩
  · let W : Γ → (Ver s N).1 := fun μ => H.obj (V μ.1)
    let φ : ∀ μ : Γ, W μ ≅ Ver.reducedObj P ⟨μ.1, mem_reduced_of_admissible ((hΓ _).1 μ.2)⟩ :=
      fun μ => (hV _ ((hΓ _).1 μ.2)).some
    have h : (Matrix.of fun μ ν : Γ =>
        TensorCat.endScalar ℂ (TensorCat.sPairing θ (V μ.1) (V ν.1))) =
        Matrix.of fun μ ν : Γ =>
          TensorCat.endScalar ℂ (TensorCat.sPairing (Ver.twist hc) (W μ) (W ν)) := by
      ext μ ν
      exact (TensorCat.endScalar_sPairing_map ℂ H hθ (V μ.1) (V ν.1)).symm
    classical
    refine (congrArg Matrix.det h).trans_ne
      (TensorCat.det_sPairing_ne_zero hmod W (fun μ => ?_) (fun μ ν e => ?_) fun X hX => ?_)
    · have := hsimple ⟨μ.1, mem_reduced_of_admissible ((hΓ _).1 μ.2)⟩
      exact Simple.of_iso (φ μ)
    · obtain ⟨e⟩ := e
      exact Subtype.ext (congrArg (fun a : Reduced N (N + K) => a.1)
        (hinj _ _ ⟨(φ μ).symm ≪≫ e ≪≫ φ ν⟩))
    · obtain ⟨μ, h₁, h₂, ⟨e⟩⟩ := Ver.exists_reduced_of_simple hN hl hnl hP hidem X hX
      let a : Γ := ⟨μ, (hΓ μ).2 (hmem ⟨μ, h₁, h₂⟩)⟩
      exact ⟨a, ⟨e ≪≫ (φ a).symm⟩⟩

end VerlindeSL
