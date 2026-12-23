/-
The torsion of a based chain complex: existence of the auxiliary choices, independence of the
torsion from them, change of bases.
-/
import Canon.Lemmas.Torsion.Bridge
import Canon.Lemmas.Torsion.SplitComplex
import Canon.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The torsion of a based chain complex is well defined

For a based chain complex over a field with based homology:

* auxiliary choices (`Torsion.IsSplitting`) exist and give bases of the chain spaces;
* two families of auxiliary choices give the same alternating product of determinants, up to the
  determinants of the change of the homology bases;
* hence a value of the torsion exists exactly when the chain spaces vanish above some degree
  (`Torsion.exists_isTorsionValue_iff`) and is unique (`Torsion.isTorsionValue_unique`);
* `Torsion.torsion` is this value (`Torsion.isTorsionValue_torsion`), and `0` otherwise; the
  effect of a change of bases;
* the torsion of a complex whose bases are in normal form, and of the split complexes
  `Torsion.Split.complex`.
-/

/-!
## Splittings of a based chain complex

For auxiliary choices `b`, `z` as in `Torsion.IsSplitting`, the juxtaposed sequence
`∂(b_{i+1}) h_i b_i` is a basis of `C_i` (`IsSplitting.basis`), and such choices exist
(`exists_isSplitting`).
-/

section Splitting

open CategoryTheory

namespace Torsion

universe u v

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ} {k : ℕ → ℕ}
  {h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)} {r : ℕ → ℕ}
  {b : ∀ i, Fin (r i) → C.X i} {z : ∀ i, Fin (k i) → C.cycles i}

/-- The first block of the juxtaposed sequence consists of the boundaries `∂(b_{i+1})`. -/
theorem juxtaposed_boundary (C : ChainComplex (ModuleCat.{v} F) ℕ) {r k : ℕ → ℕ}
    (b : ∀ i, Fin (r i) → C.X i) (z : ∀ i, Fin (k i) → C.cycles i) (i : ℕ) (j : Fin (r (i + 1))) :
    juxtaposed C b z (i + 1) i (Fin.castAdd _ (Fin.castAdd _ j)) =
      (C.d (i + 1) i).hom (b (i + 1) j) := by
  simp [juxtaposed, boundarySeq]

/-- The second block of the juxtaposed sequence consists of the cycles `z_i`. -/
theorem juxtaposed_cycle (C : ChainComplex (ModuleCat.{v} F) ℕ) {r k : ℕ → ℕ}
    (b : ∀ i, Fin (r i) → C.X i) (z : ∀ i, Fin (k i) → C.cycles i) (i : ℕ) (j : Fin (k i)) :
    juxtaposed C b z (i + 1) i (Fin.castAdd _ (Fin.natAdd _ j)) = (C.iCycles i).hom (z i j) := by
  simp [juxtaposed]

/-- The third block of the juxtaposed sequence consists of the vectors `b_i`. -/
theorem juxtaposed_chain (C : ChainComplex (ModuleCat.{v} F) ℕ) {r k : ℕ → ℕ}
    (b : ∀ i, Fin (r i) → C.X i) (z : ∀ i, Fin (k i) → C.cycles i) (i : ℕ) (j : Fin (r i)) :
    juxtaposed C b z (i + 1) i (Fin.natAdd _ j) = b i j := by
  simp [juxtaposed]

namespace IsSplitting

/-- The boundaries `∂(b_{i+1})` are linearly independent. -/
theorem linearIndependent_d (hs : IsSplitting C h b z) (i : ℕ) :
    LinearIndependent F (fun j => (C.d (i + 1) i).hom (b (i + 1) j)) :=
  hs.2.1 i

/-- The boundaries `∂(b_{i+1})` span the image of the differential. -/
theorem range_d_le (hs : IsSplitting C h b z) (i : ℕ) :
    LinearMap.range (C.d (i + 1) i).hom ≤
      Submodule.span F (Set.range (fun j => (C.d (i + 1) i).hom (b (i + 1) j))) :=
  hs.2.2.1 i

/-- The boundaries `∂(b_{i+1})` followed by the cycles `z_i` are linearly independent. -/
theorem linearIndependent_cycles (hs : IsSplitting C h b z) (i : ℕ) :
    LinearIndependent F (Fin.append (fun j => (C.d (i + 1) i).hom (b (i + 1) j))
      (fun j => (C.iCycles i).hom (z i j))) := by
  apply linearIndependent_finAppend
  have hti : ∀ x, (C.iCycles i).hom ((C.toCycles (i + 1) i).hom x) = (C.d (i + 1) i).hom x := by
    intro x
    have h := C.toCycles_i (i + 1) i
    exact congrArg (fun f => f.hom x) h
  have hli : LinearIndependent F
      (Sum.elim (fun j => (C.toCycles (i + 1) i).hom (b (i + 1) j)) (z i)) := by
    refine linearIndependent_sumElim_of_ker (C.homologyπ i).hom ?_ ?_ ?_
    · apply LinearIndependent.of_comp (C.iCycles i).hom
      have : (C.iCycles i).hom ∘ (fun j => (C.toCycles (i + 1) i).hom (b (i + 1) j)) =
          fun j => (C.d (i + 1) i).hom (b (i + 1) j) := by
        funext j
        exact hti _
      rw [this]
      exact hs.linearIndependent_d i
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, homologyπ_eq_zero_iff, hti]
      exact ⟨_, rfl⟩
    · have : (fun j => (C.homologyπ i).hom (z i j)) = h i := by
        funext j
        exact hs.2.2.2 i j
      rw [this]
      exact (h i).linearIndependent
  have hfun : Sum.elim (fun j => (C.d (i + 1) i).hom (b (i + 1) j))
      (fun j => (C.iCycles i).hom (z i j)) = (C.iCycles i).hom ∘
        Sum.elim (fun j => (C.toCycles (i + 1) i).hom (b (i + 1) j)) (z i) := by
    funext x
    cases x with
    | inl j => exact (hti _).symm
    | inr j => rfl
  rw [hfun]
  exact hli.map' (C.iCycles i).hom (LinearMap.ker_eq_bot.2 (iCycles_injective C i))

/-- The boundaries `∂(b_{i+1})` followed by the cycles `z_i` span the cycles. -/
theorem span_cycles (hs : IsSplitting C h b z) (i : ℕ) :
    Submodule.span F (Set.range (Fin.append (fun j => (C.d (i + 1) i).hom (b (i + 1) j))
      (fun j => (C.iCycles i).hom (z i j)))) = LinearMap.range (C.iCycles i).hom := by
  apply le_antisymm
  · rw [Submodule.span_le, range_finAppend']
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · have h := C.toCycles_i (i + 1) i
      exact ⟨(C.toCycles (i + 1) i).hom (b (i + 1) j), congrArg (fun f => f.hom (b (i + 1) j)) h⟩
    · exact ⟨_, rfl⟩
  · rintro _ ⟨y, rfl⟩
    -- the class of `y` is a combination of the classes of the `z i j`
    have hy : (C.homologyπ i).hom y ∈ Submodule.span F (Set.range (h i)) := by
      rw [(h i).span_eq]; trivial
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
    set y' : C.cycles i := a.sum fun j t => t • z i j with hy'
    have hπ : (C.homologyπ i).hom (y - y') = 0 := by
      rw [map_sub, hy', Finsupp.sum, map_sum]
      simp only [map_smul, hs.2.2.2]
      rw [sub_eq_zero]
      exact ha.symm
    have h1 : (C.iCycles i).hom (y - y') ∈
        Submodule.span F (Set.range (Fin.append (fun j => (C.d (i + 1) i).hom (b (i + 1) j))
          (fun j => (C.iCycles i).hom (z i j)))) := by
      have := hs.range_d_le i ((homologyπ_eq_zero_iff C i _).1 hπ)
      refine Submodule.span_mono ?_ this
      rw [range_finAppend']
      exact Set.subset_union_left
    have h2 : (C.iCycles i).hom y' ∈
        Submodule.span F (Set.range (Fin.append (fun j => (C.d (i + 1) i).hom (b (i + 1) j))
          (fun j => (C.iCycles i).hom (z i j)))) := by
      rw [hy', Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [range_finAppend']
      exact Or.inr ⟨j, rfl⟩
    have := Submodule.add_mem _ h1 h2
    rwa [← map_add, sub_add_cancel] at this

/-- The juxtaposed sequence `∂(b_{i+1}) h_i b_i` is linearly independent. -/
theorem linearIndependent_juxtaposed (hs : IsSplitting C h b z) (i : ℕ) :
    LinearIndependent F (juxtaposed C b z (i + 1) i) := by
  unfold juxtaposed boundarySeq
  apply linearIndependent_finAppend
  cases i with
  | zero =>
    have : IsEmpty (Fin (r 0)) := by rw [hs.1]; infer_instance
    refine linearIndependent_sumElim_of_ker (0 : C.X 0 →ₗ[F] C.X 0) (hs.linearIndependent_cycles 0)
      ?_ ?_
    · simp
    · exact linearIndependent_empty_type
  | succ i =>
    refine linearIndependent_sumElim_of_ker (C.d (i + 1) i).hom
      (hs.linearIndependent_cycles (i + 1)) ?_ (hs.linearIndependent_d i)
    rw [hs.span_cycles (i + 1), range_iCycles_succ]

/-- The juxtaposed sequence `∂(b_{i+1}) h_i b_i` spans `C_i`. -/
theorem span_juxtaposed (hs : IsSplitting C h b z) (i : ℕ) :
    ⊤ ≤ Submodule.span F (Set.range (juxtaposed C b z (i + 1) i)) := by
  unfold juxtaposed boundarySeq
  rw [range_finAppend]
  cases i with
  | zero =>
    refine span_sumElim_of_ker (0 : C.X 0 →ₗ[F] C.X 0) ?_ ?_
    · rw [hs.span_cycles 0, range_iCycles_zero]
      exact le_top
    · simp
  | succ i =>
    refine span_sumElim_of_ker (C.d (i + 1) i).hom ?_ (hs.range_d_le i)
    rw [hs.span_cycles (i + 1), range_iCycles_succ]

/-- The basis `∂(b_{i+1}) h_i b_i` of `C_i` given by a splitting. -/
noncomputable def basis (hs : IsSplitting C h b z) (i : ℕ) :
    Module.Basis (Fin (r (i + 1) + k i + r i)) F (C.X i) :=
  Module.Basis.mk (hs.linearIndependent_juxtaposed i) (hs.span_juxtaposed i)

@[simp]
theorem coe_basis (hs : IsSplitting C h b z) (i : ℕ) :
    ⇑(hs.basis i) = juxtaposed C b z (i + 1) i :=
  Module.Basis.coe_mk _ _

/-- The number of vectors of the given basis of `C_i` is `r_{i+1} + k_i + r_i`. -/
theorem card_eq (hs : IsSplitting C h b z) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (i : ℕ) : n i = r (i + 1) + k i + r i := by
  have h1 := Module.finrank_eq_card_basis (c i)
  have h2 := Module.finrank_eq_card_basis (hs.basis i)
  simpa using h1.symm.trans h2

/-- The determinant in the definition of the torsion, for a splitting. -/
theorem bracket_eq (hs : IsSplitting C h b z) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (i : ℕ) :
    bracket (c i) (juxtaposed C b z (i + 1) i) =
      (c i).det (juxtaposed C b z (i + 1) i ∘ Fin.cast (hs.card_eq c i)) := by
  unfold bracket
  rw [dif_pos (hs.card_eq c i)]

/-- The number of vectors of `b_{i+1}` is the rank of `∂ : C_{i+1} → C_i`. -/
theorem r_succ (hs : IsSplitting C h b z) (i : ℕ) :
    r (i + 1) = Module.finrank F (LinearMap.range (C.d (i + 1) i).hom) := by
  have hspan : Submodule.span F (Set.range (fun j => (C.d (i + 1) i).hom (b (i + 1) j))) =
      LinearMap.range (C.d (i + 1) i).hom := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    · exact hs.range_d_le i
  rw [← hspan, finrank_span_eq_card (hs.linearIndependent_d i)]
  simp

/-- Two splittings have sequences `b` of the same lengths. -/
theorem r_eq (hs : IsSplitting C h b z) {h' : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)}
    {r' : ℕ → ℕ} {b' : ∀ i, Fin (r' i) → C.X i} {z' : ∀ i, Fin (k i) → C.cycles i}
    (hs' : IsSplitting C h' b' z') : r = r' := by
  funext i
  cases i with
  | zero => rw [hs.1, hs'.1]
  | succ i => rw [hs.r_succ, hs'.r_succ]

end IsSplitting

/-- Auxiliary choices exist for every complex of finite-dimensional spaces with based
homology. -/
theorem exists_isSplitting (C : ChainComplex (ModuleCat.{v} F) ℕ)
    [∀ i, Module.Finite F (C.X i)] {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) :
    ∃ (r : ℕ → ℕ) (b : ∀ i, Fin (r i) → C.X i) (z : ∀ i, Fin (k i) → C.cycles i),
      IsSplitting C h b z := by
  classical
  let β : ∀ i, Module.Basis (Fin (Module.finrank F (LinearMap.range (C.d (i + 1) i).hom))) F
      (LinearMap.range (C.d (i + 1) i).hom) := fun i => Module.finBasis F _
  have hβ : ∀ i j, ∃ x : C.X (i + 1), (C.d (i + 1) i).hom x = (β i j : C.X i) :=
    fun i j => (β i j).2
  let r : ℕ → ℕ := fun i => Nat.casesOn i 0
    (fun i => Module.finrank F (LinearMap.range (C.d (i + 1) i).hom))
  let b : ∀ i, Fin (r i) → C.X i := fun i =>
    match i with
    | 0 => fun j => Fin.elim0 j
    | i + 1 => fun j => (hβ i j).choose
  have hb : ∀ i j, (C.d (i + 1) i).hom (b (i + 1) j) = (β i j : C.X i) :=
    fun i j => (hβ i j).choose_spec
  have hz : ∀ i j, ∃ y : C.cycles i, (C.homologyπ i).hom y = h i j :=
    fun i j => homologyπ_surjective C i (h i j)
  refine ⟨r, b, fun i j => (hz i j).choose, rfl, ?_, ?_, fun i j => (hz i j).choose_spec⟩
  · intro i
    have : boundarySeq C b (i + 1) i =
        (LinearMap.range (C.d (i + 1) i).hom).subtype ∘ (β i) := by
      funext j
      exact hb i j
    rw [this]
    exact (β i).linearIndependent.map' _ (Submodule.ker_subtype _)
  · intro i
    have : boundarySeq C b (i + 1) i =
        (LinearMap.range (C.d (i + 1) i).hom).subtype ∘ (β i) := by
      funext j
      exact hb i j
    rw [this, Set.range_comp, ← Submodule.map_span, (β i).span_eq, Submodule.map_top,
      Submodule.range_subtype]

end Torsion

end Splitting

/-!
## The torsion does not depend on the auxiliary choices

Two splittings of a chain complex (`Torsion.IsSplitting`) are related by a chain automorphism,
which carries the basis `∂(b_{i+1}) h_i b_i` of the first to that of the second
(`IsSplitting.transitionHom`). The alternating product of the determinants of its components is
the alternating product of the determinants of the maps that it induces on homology; this gives
`IsSplitting.torsionOf_eq_mul`: the two alternating products `Torsion.torsionOf` differ by the
alternating product of the determinants `[h'_i / h_i]` of the change of homology bases.
-/

section Independence

open CategoryTheory

namespace Torsion

universe u v

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ} {k r : ℕ → ℕ}
  {h h' : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)}
  {b b' : ∀ i, Fin (r i) → C.X i} {z z' : ∀ i, Fin (k i) → C.cycles i}

namespace IsSplitting

/-- The linear endomorphism of `C_i` that carries the basis `∂(b_{i+1}) h_i b_i` of one splitting
to the corresponding sequence of another. -/
noncomputable def transition (hs : IsSplitting C h b z) (b' : ∀ i, Fin (r i) → C.X i)
    (z' : ∀ i, Fin (k i) → C.cycles i) (i : ℕ) : C.X i →ₗ[F] C.X i :=
  (hs.basis i).constr F (juxtaposed C b' z' (i + 1) i)

theorem transition_juxtaposed (hs : IsSplitting C h b z) (b' : ∀ i, Fin (r i) → C.X i)
    (z' : ∀ i, Fin (k i) → C.cycles i) (i : ℕ) (j : Fin (r (i + 1) + k i + r i)) :
    hs.transition b' z' i (juxtaposed C b z (i + 1) i j) = juxtaposed C b' z' (i + 1) i j := by
  have := (hs.basis i).constr_basis F (juxtaposed C b' z' (i + 1) i) j
  rwa [coe_basis] at this

theorem transition_d_apply (hs : IsSplitting C h b z) (b' : ∀ i, Fin (r i) → C.X i)
    (z' : ∀ i, Fin (k i) → C.cycles i) (i : ℕ) (j : Fin (r (i + 1))) :
    hs.transition b' z' i ((C.d (i + 1) i).hom (b (i + 1) j)) =
      (C.d (i + 1) i).hom (b' (i + 1) j) := by
  have := hs.transition_juxtaposed b' z' i (Fin.castAdd _ (Fin.castAdd _ j))
  rwa [juxtaposed_boundary, juxtaposed_boundary] at this

theorem transition_iCycles_apply (hs : IsSplitting C h b z) (b' : ∀ i, Fin (r i) → C.X i)
    (z' : ∀ i, Fin (k i) → C.cycles i) (i : ℕ) (j : Fin (k i)) :
    hs.transition b' z' i ((C.iCycles i).hom (z i j)) = (C.iCycles i).hom (z' i j) := by
  have := hs.transition_juxtaposed b' z' i (Fin.castAdd _ (Fin.natAdd _ j))
  rwa [juxtaposed_cycle, juxtaposed_cycle] at this

/-- The transition maps commute with the differential. -/
theorem transition_comm (hs : IsSplitting C h b z) (b' : ∀ i, Fin (r i) → C.X i)
    (z' : ∀ i, Fin (k i) → C.cycles i) (i : ℕ) (x : C.X (i + 1)) :
    hs.transition b' z' i ((C.d (i + 1) i).hom x) =
      (C.d (i + 1) i).hom (hs.transition b' z' (i + 1) x) := by
  have hdd : ∀ y : C.X (i + 1 + 1), (C.d (i + 1) i).hom ((C.d (i + 1 + 1) (i + 1)).hom y) = 0 := by
    intro y
    have h := C.d_comp_d (i + 1 + 1) (i + 1) i
    exact congrArg (fun f => f.hom y) h
  have key : hs.transition b' z' i ∘ₗ (C.d (i + 1) i).hom =
      (C.d (i + 1) i).hom ∘ₗ hs.transition b' z' (i + 1) := by
    refine (hs.basis (i + 1)).ext fun j => ?_
    rw [coe_basis, LinearMap.comp_apply, LinearMap.comp_apply, transition_juxtaposed]
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left j =>
        rw [juxtaposed_boundary, juxtaposed_boundary, hdd, hdd, map_zero]
      | right j =>
        rw [juxtaposed_cycle, juxtaposed_cycle, d_iCycles_apply, d_iCycles_apply, map_zero]
    | right j =>
      rw [juxtaposed_chain, juxtaposed_chain, transition_d_apply]
  exact congrArg (fun f => f x) key

/-- The chain endomorphism that carries one splitting to another. -/
noncomputable def transitionHom (hs : IsSplitting C h b z) (b' : ∀ i, Fin (r i) → C.X i)
    (z' : ∀ i, Fin (k i) → C.cycles i) : C ⟶ C where
  f i := ModuleCat.ofHom (hs.transition b' z' i)
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    ext x
    exact (hs.transition_comm b' z' j x).symm

@[simp]
theorem transitionHom_f (hs : IsSplitting C h b z) (b' : ∀ i, Fin (r i) → C.X i)
    (z' : ∀ i, Fin (k i) → C.cycles i) (i : ℕ) :
    ((hs.transitionHom b' z').f i).hom = hs.transition b' z' i :=
  rfl

/-- The transition between two splittings is injective in every degree. -/
theorem transition_injective (hs : IsSplitting C h b z) (hs' : IsSplitting C h' b' z') (i : ℕ) :
    Function.Injective (hs.transition b' z' i) := by
  have key : hs'.transition b z i ∘ₗ hs.transition b' z' i = LinearMap.id := by
    refine (hs.basis i).ext fun j => ?_
    rw [coe_basis, LinearMap.comp_apply, transition_juxtaposed, transition_juxtaposed,
      LinearMap.id_apply]
  have hleft : Function.LeftInverse (hs'.transition b z i) (hs.transition b' z' i) :=
    fun x => congrArg (fun f => f x) key
  exact hleft.injective

/-- The determinant of the transition between two splittings. -/
theorem det_transition (hs : IsSplitting C h b z) (b' : ∀ i, Fin (r i) → C.X i)
    (z' : ∀ i, Fin (k i) → C.cycles i) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (i : ℕ) :
    bracket (c i) (juxtaposed C b' z' (i + 1) i) =
      LinearMap.det (hs.transition b' z' i) * bracket (c i) (juxtaposed C b z (i + 1) i) := by
  rw [hs.bracket_eq c, ← Module.Basis.det_comp]
  unfold bracket
  rw [dif_pos (hs.card_eq c i)]
  congr 1
  funext j
  exact (hs.transition_juxtaposed b' z' i _).symm

/-- The map induced on homology by the transition between two splittings carries the homology
basis of the first to the homology basis of the second. -/
theorem homologyMap_transitionHom (hs : IsSplitting C h b z) (hs' : IsSplitting C h' b' z')
    (i : ℕ) (j : Fin (k i)) :
    (HomologicalComplex.homologyMap (hs.transitionHom b' z') i).hom (h i j) = h' i j := by
  have hcm : (HomologicalComplex.cyclesMap (hs.transitionHom b' z') i).hom (z i j) = z' i j := by
    apply iCycles_injective C i
    have h := HomologicalComplex.cyclesMap_i (hs.transitionHom b' z') i
    have h2 := congrArg (fun f => f.hom (z i j)) h
    refine h2.trans ?_
    exact hs.transition_iCycles_apply b' z' i j
  have hnat := HomologicalComplex.homologyπ_naturality (hs.transitionHom b' z') i
  have h2 := congrArg (fun f => f.hom (z i j)) hnat
  rw [← hs.2.2.2 i j, ← hs'.2.2.2 i j, ← hcm]
  exact h2

/-- The determinant of the map induced on homology by the transition between two splittings. -/
theorem det_homologyMap_transitionHom (hs : IsSplitting C h b z)
    (hs' : IsSplitting C h' b' z') (i : ℕ) :
    LinearMap.det (HomologicalComplex.homologyMap (hs.transitionHom b' z') i).hom =
      (h i).det (h' i) := by
  have : ⇑(h' i) = (HomologicalComplex.homologyMap (hs.transitionHom b' z') i).hom ∘ ⇑(h i) := by
    funext j
    exact (hs.homologyMap_transitionHom hs' i j).symm
  rw [this, Module.Basis.det_comp, Module.Basis.det_self, mul_one]

/-- The factor of the torsion in a degree where the complex vanishes is `1`. -/
theorem bracket_eq_one (hs : IsSplitting C h b z) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (i : ℕ) (hi : n i = 0) :
    bracket (c i) (juxtaposed C b z (i + 1) i) = 1 := by
  rw [hs.bracket_eq c]
  have hempty : IsEmpty (Fin (n i)) := by rw [hi]; infer_instance
  have hsub : Subsingleton (C.X i) := (c i).repr.injective.subsingleton
  have : juxtaposed C b z (i + 1) i ∘ Fin.cast (hs.card_eq c i) = c i := Subsingleton.elim _ _
  rw [this, Module.Basis.det_self]

/-- **The torsion and the auxiliary choices.** For a complex that vanishes above degree `m`, the
alternating products of two splittings, for homology bases `h` and `h'`, differ by the
alternating product of the determinants `[h'_i / h_i]`. -/
theorem torsionOf_eq_mul (hs : IsSplitting C h b z) (hs' : IsSplitting C h' b' z') {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    torsionOf C c b' z' m =
      (∏ i ∈ Finset.range (m + 1), (h i).det (h' i) ^ ((-1 : ℤ) ^ (i + 1))) *
        torsionOf C c b z m := by
  have hfin : ∀ i, Module.Finite F (C.X i) := fun i => Module.Finite.of_basis (c i)
  unfold torsionOf
  have hsub : Subsingleton (C.X (m + 1)) := by
    have hempty : IsEmpty (Fin (n (m + 1))) := by
      rw [hm (m + 1) (Nat.lt_succ_self m)]; infer_instance
    exact (c (m + 1)).repr.injective.subsingleton
  have hprod := prod_det_f_zpow_of_bounded (hs.transitionHom b' z')
    (fun i => hs.transition_injective hs' i) m hsub
  simp only [transitionHom_f, hs.det_homologyMap_transitionHom hs'] at hprod
  rw [← hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mul_zpow, hs.det_transition b' z' c]

end IsSplitting

end Torsion

end Independence

/-!
## The value of the torsion is unique

For a based chain complex `C` over a field with based homology:

* `Torsion.exists_isTorsionValue_iff`: there is a value of the torsion exactly when the chain
  spaces vanish above some degree;
* `Torsion.isTorsionValue_unique`: there is at most one;
* `Torsion.IsTorsionValue.eq_torsionOf`: it is the alternating product of any auxiliary choices;
* `Torsion.IsTorsionValue.homology_basis_change`, `Torsion.IsTorsionValue.chain_basis_change`:
  the effect of a change of the bases of the homology and of the chain spaces.
-/

section Unique

open CategoryTheory

namespace Torsion

universe u v

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ} {n k : ℕ → ℕ}
  {c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)}
  {h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)}

/-- A space with a basis of `n` vectors is zero exactly when `n = 0`. -/
theorem card_eq_zero_iff_subsingleton {V : Type v} [AddCommGroup V] [Module F V] {n : ℕ}
    (c : Module.Basis (Fin n) F V) : n = 0 ↔ Subsingleton V := by
  constructor
  · intro hn
    have hempty : IsEmpty (Fin n) := by rw [hn]; infer_instance
    exact c.repr.injective.subsingleton
  · intro hV
    have h1 := Module.finrank_eq_card_basis c
    rw [Module.finrank_zero_of_subsingleton, Fintype.card_fin] at h1
    exact h1.symm

/-- Degrees in which the complex vanishes do not contribute to the alternating product. -/
theorem IsSplitting.torsionOf_eq_of_le {r : ℕ → ℕ} {b : ∀ i, Fin (r i) → C.X i}
    {z : ∀ i, Fin (k i) → C.cycles i} (hs : IsSplitting C h b z)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) {m m' : ℕ} (hmm : m ≤ m')
    (hm : ∀ i, m < i → n i = 0) : torsionOf C c b z m' = torsionOf C c b z m := by
  unfold torsionOf
  symm
  refine Finset.prod_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
  rw [Finset.mem_range] at hi
  rw [hs.bracket_eq_one c i (hm i (by omega)), one_zpow]

/-- The alternating product of auxiliary choices is a value of the torsion, for a complex that
vanishes above degree `m`. -/
theorem IsSplitting.isTorsionValue {r : ℕ → ℕ} {b : ∀ i, Fin (r i) → C.X i}
    {z : ∀ i, Fin (k i) → C.cycles i} (hs : IsSplitting C h b z)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    IsTorsionValue C c h (torsionOf C c b z m) :=
  ⟨m, r, b, z, fun i hi => (card_eq_zero_iff_subsingleton (c i)).1 (hm i hi), hs, rfl⟩

/-- Two alternating products for the same bases agree, whatever the auxiliary choices. -/
theorem IsSplitting.torsionOf_eq {r r' : ℕ → ℕ} {b : ∀ i, Fin (r i) → C.X i}
    {z : ∀ i, Fin (k i) → C.cycles i} {b' : ∀ i, Fin (r' i) → C.X i}
    {z' : ∀ i, Fin (k i) → C.cycles i} (hs : IsSplitting C h b z) (hs' : IsSplitting C h b' z')
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    torsionOf C c b' z' m = torsionOf C c b z m := by
  obtain rfl := hs.r_eq hs'
  rw [hs.torsionOf_eq_mul hs' c m hm]
  have h1 : ∀ i, (h i).det (h i) = 1 := fun i => (h i).det_self
  simp only [h1, one_zpow, Finset.prod_const_one, one_mul]

/-- A based chain complex with based homology that vanishes above degree `m` has a value of the
torsion. -/
theorem exists_isTorsionValue (C : ChainComplex (ModuleCat.{v} F) ℕ)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    ∃ t, IsTorsionValue C c h t := by
  have hfin : ∀ i, Module.Finite F (C.X i) := fun i => Module.Finite.of_basis (c i)
  obtain ⟨r, b, z, hs⟩ := exists_isSplitting C h
  exact ⟨_, hs.isTorsionValue c m hm⟩

/-- A based chain complex with based homology has a value of the torsion exactly when its chain
spaces vanish above some degree. -/
theorem exists_isTorsionValue_iff :
    (∃ t, IsTorsionValue C c h t) ↔ ∃ m, ∀ i, m < i → n i = 0 := by
  constructor
  · rintro ⟨t, m, r, b, z, hm, -, -⟩
    exact ⟨m, fun i hi => (card_eq_zero_iff_subsingleton (c i)).2 (hm i hi)⟩
  · rintro ⟨m, hm⟩
    exact exists_isTorsionValue C c h m hm

/-- The value of the torsion does not depend on the auxiliary choices. -/
theorem isTorsionValue_unique {t t' : F} (ht : IsTorsionValue C c h t)
    (ht' : IsTorsionValue C c h t') : t = t' := by
  obtain ⟨m, r, b, z, hm, hs, rfl⟩ := ht
  obtain ⟨m', r', b', z', hm', hs', rfl⟩ := ht'
  have hn : ∀ i, m < i → n i = 0 :=
    fun i hi => (card_eq_zero_iff_subsingleton (c i)).2 (hm i hi)
  have hn' : ∀ i, m' < i → n i = 0 :=
    fun i hi => (card_eq_zero_iff_subsingleton (c i)).2 (hm' i hi)
  rw [← hs.torsionOf_eq_of_le c (le_max_left m m') hn,
    ← hs'.torsionOf_eq_of_le c (le_max_right m m') hn']
  exact (hs.torsionOf_eq hs' c (max m m') fun i hi => hn i (by omega)).symm

/-- A value of the torsion of a complex that vanishes above degree `m` is the alternating product
of any auxiliary choices. -/
theorem IsTorsionValue.eq_torsionOf {t : F} (ht : IsTorsionValue C c h t) {r : ℕ → ℕ}
    {b : ∀ i, Fin (r i) → C.X i} {z : ∀ i, Fin (k i) → C.cycles i} (hs : IsSplitting C h b z)
    (m : ℕ) (hm : ∀ i, m < i → n i = 0) : t = torsionOf C c b z m :=
  isTorsionValue_unique ht (hs.isTorsionValue c m hm)

/-- The determinant in the definition of the torsion is not zero. -/
theorem IsSplitting.bracket_ne_zero {r : ℕ → ℕ} {b : ∀ i, Fin (r i) → C.X i}
    {z : ∀ i, Fin (k i) → C.cycles i} (hs : IsSplitting C h b z)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (i : ℕ) :
    bracket (c i) (juxtaposed C b z (i + 1) i) ≠ 0 := by
  rw [hs.bracket_eq c i]
  have hunit := (c i).isUnit_det ((hs.basis i).reindex (finCongr (hs.card_eq c i)).symm)
  have hfun : ⇑((hs.basis i).reindex (finCongr (hs.card_eq c i)).symm) =
      juxtaposed C b z (i + 1) i ∘ Fin.cast (hs.card_eq c i) := by
    funext j
    simp
  rw [hfun] at hunit
  exact hunit.ne_zero

/-- A value of the torsion is not zero. -/
theorem IsTorsionValue.ne_zero {t : F} (ht : IsTorsionValue C c h t) : t ≠ 0 := by
  obtain ⟨m, r, b, z, hm, hs, rfl⟩ := ht
  unfold torsionOf
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact zpow_ne_zero _ (hs.bracket_ne_zero c i)

/-- **Change of the homology bases.** Replacing the bases `h_i` of the homology by bases `h'_i`
multiplies the torsion by `∏_i [h'_i / h_i]^{(-1)^{i+1}}`. -/
theorem IsTorsionValue.homology_basis_change {t : F} (ht : IsTorsionValue C c h t)
    (h' : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (m : ℕ)
    (hm : ∀ i, m < i → n i = 0) :
    IsTorsionValue C c h'
      ((∏ i ∈ Finset.range (m + 1), (h i).det (h' i) ^ ((-1 : ℤ) ^ (i + 1))) * t) := by
  have hfin : ∀ i, Module.Finite F (C.X i) := fun i => Module.Finite.of_basis (c i)
  obtain ⟨r, b, z, hs⟩ := exists_isSplitting C h
  obtain ⟨r', b', z', hs'⟩ := exists_isSplitting C h'
  obtain rfl := hs.r_eq hs'
  rw [ht.eq_torsionOf hs m hm, ← hs.torsionOf_eq_mul hs' c m hm]
  exact hs'.isTorsionValue c m hm

/-- Expanding a sequence of vectors in two bases: `[v / c'] = [c / c'] [v / c]`. -/
theorem bracket_basis_change {V : Type v} [AddCommGroup V] [Module F V] {n N : ℕ}
    (c c' : Module.Basis (Fin n) F V) (v : Fin N → V) :
    bracket c' v = c'.det c * bracket c v := by
  unfold bracket
  by_cases hN : n = N
  · rw [dif_pos hN, dif_pos hN, Module.Basis.det_apply, Module.Basis.det_apply,
      Module.Basis.det_apply, ← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix]
  · rw [dif_neg hN, dif_neg hN, mul_zero]

/-- **Change of the chain bases.** Replacing the bases `c_i` of the chain spaces by bases `c'_i`
multiplies the torsion by `∏_i [c_i / c'_i]^{(-1)^{i+1}}`. -/
theorem IsTorsionValue.chain_basis_change {t : F} (ht : IsTorsionValue C c h t)
    (c' : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    IsTorsionValue C c' h
      ((∏ i ∈ Finset.range (m + 1), (c' i).det (c i) ^ ((-1 : ℤ) ^ (i + 1))) * t) := by
  have hfin : ∀ i, Module.Finite F (C.X i) := fun i => Module.Finite.of_basis (c i)
  obtain ⟨r, b, z, hs⟩ := exists_isSplitting C h
  have : (∏ i ∈ Finset.range (m + 1), (c' i).det (c i) ^ ((-1 : ℤ) ^ (i + 1))) *
      torsionOf C c b z m = torsionOf C c' b z m := by
    unfold torsionOf
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_zpow, bracket_basis_change (c i) (c' i)]
  rw [ht.eq_torsionOf hs m hm, this]
  exact hs.isTorsionValue c' m hm

end Torsion

end Unique

/-!
## The torsion is well defined

For a based chain complex `C` over a field with based homology which vanishes above some degree
`m`:

* `Torsion.isTorsionValue_torsion`, `Torsion.IsTorsionValue.eq_torsion`: the torsion is the only
  value of the torsion;
* `Torsion.torsion_eq_torsionOf`: the torsion is the alternating product of any auxiliary
  choices, and `Torsion.torsion_eq_prod` writes it with the bases of the chain spaces that these
  choices give;
* `Torsion.torsion_ne_zero`, `Torsion.torsion_eq_zero_iff`: it is non-zero, and the torsion
  is `0` exactly for the complexes that do not vanish above any degree;
* `Torsion.torsion_homology_basis_change`, `Torsion.torsion_chain_basis_change`: the effect of a
  change of the bases of the homology and of the chain spaces.
-/

section WellDefined

open CategoryTheory

namespace Torsion

universe u v

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ} {n k : ℕ → ℕ}
  {c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)}
  {h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)}

/-- The torsion of a complex that vanishes above degree `m` is a value of the torsion. -/
theorem isTorsionValue_torsion (C : ChainComplex (ModuleCat.{v} F) ℕ)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    IsTorsionValue C c h (torsion C c h) := by
  have hex := exists_isTorsionValue C c h m hm
  unfold torsion
  rw [dif_pos hex]
  exact hex.choose_spec

/-- A value of the torsion is the torsion. -/
theorem IsTorsionValue.eq_torsion {t : F} (ht : IsTorsionValue C c h t) : t = torsion C c h := by
  have hex : ∃ t, IsTorsionValue C c h t := ⟨t, ht⟩
  unfold torsion
  rw [dif_pos hex]
  exact isTorsionValue_unique ht hex.choose_spec

/-- The torsion of a complex with infinitely many non-zero chain spaces is set to `0`. -/
theorem torsion_of_unbounded (C : ChainComplex (ModuleCat.{v} F) ℕ)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (hn : ¬ ∃ m, ∀ i, m < i → n i = 0) :
    torsion C c h = 0 := by
  unfold torsion
  rw [dif_neg fun hex => hn (exists_isTorsionValue_iff.1 hex)]

/-- The torsion of a complex that vanishes above degree `m` is the alternating product of any
auxiliary choices. -/
theorem torsion_eq_torsionOf {r : ℕ → ℕ} {b : ∀ i, Fin (r i) → C.X i}
    {z : ∀ i, Fin (k i) → C.cycles i} (hs : IsSplitting C h b z)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    torsion C c h = torsionOf C c b z m :=
  (hs.isTorsionValue c m hm).eq_torsion.symm

/-- The torsion of a complex that vanishes above degree `m` as a product over the degrees
`0, …, m`, for any auxiliary choices. -/
theorem torsion_eq_prod {r : ℕ → ℕ} {b : ∀ i, Fin (r i) → C.X i}
    {z : ∀ i, Fin (k i) → C.cycles i} (hs : IsSplitting C h b z)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    torsion C c h = ∏ i ∈ Finset.range (m + 1),
      bracket (c i) (juxtaposed C b z (i + 1) i) ^ ((-1 : ℤ) ^ (i + 1)) :=
  torsion_eq_torsionOf hs c m hm

/-- The torsion of a based chain complex that vanishes above degree `m` is not zero. -/
theorem torsion_ne_zero (C : ChainComplex (ModuleCat.{v} F) ℕ)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    torsion C c h ≠ 0 :=
  (isTorsionValue_torsion C c h m hm).ne_zero

/-- The torsion is zero exactly for the complexes with infinitely many non-zero chain spaces. -/
theorem torsion_eq_zero_iff (C : ChainComplex (ModuleCat.{v} F) ℕ)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) :
    torsion C c h = 0 ↔ ¬ ∃ m, ∀ i, m < i → n i = 0 := by
  constructor
  · rintro h0 ⟨m, hm⟩
    exact torsion_ne_zero C c h m hm h0
  · exact torsion_of_unbounded C c h

/-- **Change of the homology bases.** Replacing the bases `h_i` of the homology by bases `h'_i`
multiplies the torsion by `∏_i [h'_i / h_i]^{(-1)^{i+1}}`. -/
theorem torsion_homology_basis_change (C : ChainComplex (ModuleCat.{v} F) ℕ)
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h h' : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (m : ℕ)
    (hm : ∀ i, m < i → n i = 0) :
    torsion C c h' =
      (∏ i ∈ Finset.range (m + 1), (h i).det (h' i) ^ ((-1 : ℤ) ^ (i + 1))) * torsion C c h :=
  ((isTorsionValue_torsion C c h m hm).homology_basis_change h' m hm).eq_torsion.symm

/-- **Change of the chain bases.** Replacing the bases `c_i` of the chain spaces by bases `c'_i`
multiplies the torsion by `∏_i [c_i / c'_i]^{(-1)^{i+1}}`. -/
theorem torsion_chain_basis_change (C : ChainComplex (ModuleCat.{v} F) ℕ)
    (c c' : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (m : ℕ)
    (hm : ∀ i, m < i → n i = 0) :
    torsion C c' h =
      (∏ i ∈ Finset.range (m + 1), (c' i).det (c i) ^ ((-1 : ℤ) ^ (i + 1))) * torsion C c h :=
  ((isTorsionValue_torsion C c h m hm).chain_basis_change c' m hm).eq_torsion.symm

end Torsion

end WellDefined

/-!
## The torsion of a complex in normal form

A based complex is in normal form when each chain basis `c_i` consists of three blocks of
`r_{i+1}`, `k_i` and `r_i` vectors, the differential sends the `j`-th vector of the third block
of `c_{i+1}` to a non-zero multiple `lam i j` of the `j`-th vector of the first block of `c_i`,
and the vectors of the middle block of `c_i` are cycles whose classes form the basis `h_i` of
the homology. Its torsion is `∏_i (∏_j lam i j)^{(-1)^{i+1}}`
(`Torsion.torsion_eq_prod_of_adapted`). Examples: the split complexes `Torsion.Split.complex`,
and every based complex `ℚ --3--> ℚ³ --2--> ℚ` (`Torsion.torsion_eq_three_halves`).
-/

section Adapted

open CategoryTheory

namespace Torsion

universe u v

section

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ} {r k : ℕ → ℕ}
  {c : ∀ i, Module.Basis (Fin (r (i + 1) + k i + r i)) F (C.X i)}
  {h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)} {lam : ∀ i, Fin (r (i + 1)) → F}

/-- For chain bases in normal form, the vectors of the third blocks and cycles given by the
vectors of the middle blocks are auxiliary choices for the torsion, and the determinant of the
sequence `∂(b_{i+1}) h_i b_i` is the product of the scalars `lam i j`. -/
theorem isSplitting_of_adapted (hr : r 0 = 0) (hlam : ∀ i j, lam i j ≠ 0)
    (hd : ∀ i j, (C.d (i + 1) i).hom (c (i + 1) (Fin.natAdd _ j)) =
      lam i j • c i (Fin.castAdd _ (Fin.castAdd _ j)))
    (z : ∀ i, Fin (k i) → C.cycles i)
    (hz : ∀ i j, (C.iCycles i).hom (z i j) = c i (Fin.castAdd _ (Fin.natAdd _ j)))
    (hh : ∀ i j, (C.homologyπ i).hom (z i j) = h i j) :
    IsSplitting C h (fun i j => c i (Fin.natAdd _ j)) z ∧
      ∀ i, bracket (c i) (juxtaposed C (fun i j => c i (Fin.natAdd _ j)) z (i + 1) i) =
        ∏ j, lam i j := by
  have hjux : ∀ i, juxtaposed C (fun i j => c i (Fin.natAdd _ j)) z (i + 1) i =
      fun p => Split.scale r k lam i p • c i p := by
    intro i
    funext p
    unfold Split.scale juxtaposed boundarySeq
    induction p using Fin.addCases with
    | left p =>
      induction p using Fin.addCases with
      | left j => simp only [Fin.append_left]; exact hd i j
      | right j => simp only [Fin.append_left, Fin.append_right, one_smul]; exact hz i j
    | right j => simp only [Fin.append_right, one_smul]
  have hunit := Split.isUnit_scale r k lam hlam
  have hfun : ∀ i, ⇑((c i).isUnitSMul (hunit i)) =
      juxtaposed C (fun i j => c i (Fin.natAdd _ j)) z (i + 1) i := by
    intro i
    rw [hjux i]
    exact funext fun p => Module.Basis.isUnitSMul_apply _ p
  have hli : ∀ i, LinearIndependent F
      (juxtaposed C (fun i j => c i (Fin.natAdd _ j)) z (i + 1) i) := by
    intro i
    rw [← hfun i]
    exact ((c i).isUnitSMul (hunit i)).linearIndependent
  have hsp : ∀ i, ⊤ ≤ Submodule.span F
      (Set.range (juxtaposed C (fun i j => c i (Fin.natAdd _ j)) z (i + 1) i)) := by
    intro i
    rw [← hfun i, ((c i).isUnitSMul (hunit i)).span_eq]
  have h1 : ∀ i, LinearIndependent F (boundarySeq C (fun i j => c i (Fin.natAdd _ j)) (i + 1) i) := by
    intro i
    exact linearIndependent_boundary_of_adapted (b := fun i j => c i (Fin.natAdd _ j)) (z := z) hli i
  have h2 : ∀ i, LinearMap.range (C.d (i + 1) i).hom ≤
    Submodule.span F (Set.range (boundarySeq C (fun i j => c i (Fin.natAdd _ j)) (i + 1) i)) := by
    intro i
    exact range_d_le_span_of_adapted (b := fun i j => c i (Fin.natAdd _ j)) (z := z) hsp i
  refine ⟨⟨hr, h1, h2, hh⟩, fun i => ?_⟩
  unfold bracket
  rw [dif_pos rfl]
  have hcast : juxtaposed C (fun i j => c i (Fin.natAdd _ j)) z (i + 1) i ∘ Fin.cast rfl =
      ⇑((c i).isUnitSMul (hunit i)) := by
    rw [hfun i]
    rfl
  rw [hcast, (c i).det_isUnitSMul (hunit i)]
  unfold Split.scale
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp

/-- **The torsion of a complex in normal form.** Let the chain bases `c_i` consist of three
blocks of `r_{i+1}`, `k_i` and `r_i` vectors, such that `∂` sends the `j`-th vector of the third
block of `c_{i+1}` to `lam i j ≠ 0` times the `j`-th vector of the first block of `c_i`, and such
that the vectors of the middle block of `c_i` are cycles whose classes are the vectors of the
homology basis `h_i`. Then the torsion is `∏_i (∏_j lam i j)^{(-1)^{i+1}}`. -/
theorem torsion_eq_prod_of_adapted (hr : r 0 = 0) (hlam : ∀ i j, lam i j ≠ 0)
    (hd : ∀ i j, (C.d (i + 1) i).hom (c (i + 1) (Fin.natAdd _ j)) =
      lam i j • c i (Fin.castAdd _ (Fin.castAdd _ j)))
    (hz : ∀ i j, ∃ y : C.cycles i, (C.iCycles i).hom y = c i (Fin.castAdd _ (Fin.natAdd _ j)) ∧
      (C.homologyπ i).hom y = h i j)
    (m : ℕ) (hm : ∀ i, m ≤ i → r i = 0 ∧ k i = 0) :
    torsion C c h = ∏ i ∈ Finset.range m, (∏ j, lam i j) ^ ((-1 : ℤ) ^ (i + 1)) := by
  choose z hz1 hz2 using hz
  obtain ⟨hs, hbr⟩ := isSplitting_of_adapted hr hlam hd z hz1 hz2
  have hm' : ∀ i, m < i → r (i + 1) + k i + r i = 0 := by
    intro i hi
    rw [(hm (i + 1) (by omega)).1, (hm i (by omega)).1, (hm i (by omega)).2]
  rw [torsion_eq_prod hs c m hm', Finset.prod_range_succ]
  have hempty : IsEmpty (Fin (r (m + 1))) := by
    rw [(hm (m + 1) (by omega)).1]; infer_instance
  rw [hbr m, Fintype.prod_empty (lam m), one_zpow, mul_one]
  exact Finset.prod_congr rfl fun i _ => by rw [hbr i]

end

/-- Every based complex `ℚ --3--> ℚ³ --2--> ℚ` whose homology is based by the class of the
second basis vector of `ℚ³` has the torsion `3 / 2`. -/
theorem torsion_eq_three_halves (C : ChainComplex (ModuleCat.{v} ℚ) ℕ) {n k : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) ℚ (C.X i))
    (h : ∀ i, Module.Basis (Fin (k i)) ℚ (C.homology i))
    (hn : ∀ i, n i = if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1 else 0)
    (hk : ∀ i, k i = if i = 1 then 1 else 0)
    (v : Fin (n 0)) (w₀ w₁ w₂ : Fin (n 1)) (u : Fin (n 2)) (hw : w₀ < w₁ ∧ w₁ < w₂)
    (hu : (C.d 2 1).hom (c 2 u) = (3 : ℚ) • c 1 w₀)
    (hw₂ : (C.d 1 0).hom (c 1 w₂) = (2 : ℚ) • c 0 v)
    (y : C.cycles 1) (hy : (C.iCycles 1).hom y = c 1 w₁)
    (hh : ∀ j, h 1 j = (C.homologyπ 1).hom y) :
    torsion C c h = 3 / 2 := by
  obtain rfl : k = Split.exBetti := funext fun i => by rw [hk]; rfl
  obtain rfl : n = fun i => Split.exRank (i + 1) + Split.exBetti i + Split.exRank i :=
    funext fun i => by rw [hn, Split.ex_card]
  have hw2 : (w₂ : ℕ) < 3 := w₂.isLt
  have hv : (v : ℕ) < 1 := v.isLt
  have hu1 : (u : ℕ) < 1 := u.isLt
  obtain ⟨hw01, hw12⟩ := hw
  rw [Fin.lt_def] at hw01 hw12
  have hd : ∀ i (j : Fin (Split.exRank (i + 1))),
      (C.d (i + 1) i).hom (c (i + 1) (Fin.natAdd _ j)) =
        Split.exScalar i j • c i (Fin.castAdd _ (Fin.castAdd _ j)) := by
    intro i j
    rcases i with _ | _ | i
    · have hj : (j : ℕ) < 1 := j.isLt
      have e1 : Fin.natAdd (Split.exRank (0 + 1 + 1) + Split.exBetti (0 + 1)) j = w₂ :=
        Fin.ext (by
          rw [Fin.val_natAdd]
          change 2 + (j : ℕ) = w₂
          omega)
      have e2 : Fin.castAdd (Split.exRank 0) (Fin.castAdd (Split.exBetti 0) j) = v :=
        Fin.ext (by
          rw [Fin.val_castAdd, Fin.val_castAdd]
          omega)
      rw [e1, e2]
      exact hw₂
    · have hj : (j : ℕ) < 1 := j.isLt
      have e1 : Fin.natAdd (Split.exRank (1 + 1 + 1) + Split.exBetti (1 + 1)) j = u :=
        Fin.ext (by
          rw [Fin.val_natAdd]
          change 0 + (j : ℕ) = u
          omega)
      have e2 : Fin.castAdd (Split.exRank 1) (Fin.castAdd (Split.exBetti 1) j) = w₀ :=
        Fin.ext (by
          rw [Fin.val_castAdd, Fin.val_castAdd]
          omega)
      rw [e1, e2]
      exact hu
    · have h0 := (Split.exRank_eq_zero (i + 1 + 1 + 1) (by omega)).1
      exact absurd (lt_of_lt_of_eq j.isLt h0) (Nat.not_lt_zero _)
  have hz : ∀ i (j : Fin (Split.exBetti i)), ∃ y' : C.cycles i,
      (C.iCycles i).hom y' = c i (Fin.castAdd _ (Fin.natAdd _ j)) ∧
        (C.homologyπ i).hom y' = h i j := by
    intro i j
    rcases i with _ | _ | i
    · exact absurd j.isLt (Nat.not_lt_zero _)
    · have hj : (j : ℕ) < 1 := j.isLt
      refine ⟨y, ?_, (hh j).symm⟩
      rw [hy]
      congr 1
      exact Fin.ext (by
        rw [Fin.val_castAdd, Fin.val_natAdd]
        change (w₁ : ℕ) = 1 + (j : ℕ)
        omega)
    · have h0 : Split.exBetti (i + 1 + 1) = 0 := by
        unfold Split.exBetti
        rw [if_neg (by omega)]
      exact absurd (lt_of_lt_of_eq j.isLt h0) (Nat.not_lt_zero _)
  rw [torsion_eq_prod_of_adapted (c := c) (h := h) Split.exRank_zero Split.exScalar_ne_zero hd hz
    3 Split.exRank_eq_zero, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one, Split.prod_exScalar_zero, Split.prod_exScalar_one,
    Split.prod_exScalar_two]
  norm_num

namespace Split

variable {F : Type u} [Field F] (r k : ℕ → ℕ) (lam : ∀ i, Fin (r (i + 1)) → F)

/-- The torsion of a split complex that vanishes from degree `m` on. -/
theorem torsion_eq (hr : r 0 = 0) (hlam : ∀ i j, lam i j ≠ 0) (m : ℕ)
    (hm : ∀ i, m ≤ i → r i = 0 ∧ k i = 0) :
    torsion (complex r k lam) (chainBasis r k lam) (homologyBasis r k lam hr hlam) =
      ∏ i ∈ Finset.range m, (∏ j, lam i j) ^ ((-1 : ℤ) ^ (i + 1)) :=
  torsion_eq_prod_of_adapted (c := chainBasis r k lam) hr hlam (d_b r k lam)
    (fun i j => ⟨z r k lam i j, iCycles_z r k lam i j, homologyπ_z r k lam hr hlam i j⟩) m hm

/-- The complex `ℚ --3--> ℚ³ --2--> ℚ`, with homology spanned by the second standard vector of
`ℚ³`, has the torsion `3 / 2`. -/
theorem torsion_ex :
    torsion (complex exRank exBetti exScalar) (chainBasis exRank exBetti exScalar)
      (homologyBasis exRank exBetti exScalar exRank_zero exScalar_ne_zero) = 3 / 2 := by
  rw [torsion_eq exRank exBetti exScalar exRank_zero exScalar_ne_zero 3 exRank_eq_zero,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, prod_exScalar_zero,
    prod_exScalar_one, prod_exScalar_two]
  norm_num

end Split

end Torsion

end Adapted
