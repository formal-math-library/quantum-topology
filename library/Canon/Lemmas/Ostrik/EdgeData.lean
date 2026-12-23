/-
The coefficients of a self-adjoint endofunctor on the edges of its graph.
-/
import Canon.Lemmas.Semisimple.MorphismFormula
import Canon.Lemmas.Semisimple.SchurMultiplicity
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Self-adjoint endofunctors of semisimple categories

Let `L : I → M` be a Hom-orthogonal family of nonzero objects with scalar endomorphisms in a
linear category `M`, let every object be a finite direct sum of members, and let `F` be a linear
endofunctor of `M` with an adjunction `F ⊣ F`, such as the action of an object with a pairing
with itself. The graph of `F` has `dim (F (L i) ⟶ L j)` edges from `i` to `j`.

* `TensorCat.Ostrik.finrank_map_comm`: the graph is symmetric.
* `TensorCat.Ostrik.EdgeBasis`: projections `F (L i) ⟶ L j` and inclusions exhibiting each
  `F (L i)` as the sum of the `L j` with one edge, when there are no multiple edges.
* `TensorCat.Ostrik.exists_edgeBasis`: an edge basis exists.
* `TensorCat.Ostrik.EdgeBasis.cupCoeff`, `TensorCat.Ostrik.EdgeBasis.capCoeff`: the coefficients
  of the unit and of the counit on the edges; `cupCoeff_mul_capCoeff` is the triangle identity and
  `sum_cupCoeff_mul_capCoeff` computes the loop.
* `TensorCat.Ostrik.exists_edgeRatio`: numbers on the edges that multiply to `1` with those of
  the opposite edges and add up to the loop at every vertex.
-/

universe w v u t

open CategoryTheory CategoryTheory.Semisimple

namespace TensorCat.Ostrik

variable {k : Type w} [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  {F : M ⥤ M} {I : Type t} {L : I → M}

/-- The graph of a linear self-adjoint endofunctor is symmetric. -/
theorem finrank_map_comm [F.Additive] [F.Linear k] (adj : F ⊣ F) (o : HomOrthogonal L)
    (hs : ∀ i (f : L i ⟶ L i), ∃ c : k, f = c • 𝟙 (L i)) (h0 : ∀ i, 𝟙 (L i) ≠ 0)
    (hd : ∀ Z : M, Nonempty (Decomposition L Z)) (i j : I) :
    Module.finrank k (F.obj (L i) ⟶ L j) = Module.finrank k (F.obj (L j) ⟶ L i) := by
  let e : (F.obj (L i) ⟶ L j) ≃ₗ[k] (L i ⟶ F.obj (L j)) :=
    { adj.homEquiv (L i) (L j) with
      map_add' := fun f g => by
        change adj.homEquiv _ _ (f + g) = adj.homEquiv _ _ f + adj.homEquiv _ _ g
        simp only [Adjunction.homEquiv_unit, F.map_add, Preadditive.comp_add]
      map_smul' := fun c f => by
        change adj.homEquiv _ _ (c • f) = c • adj.homEquiv _ _ f
        simp only [Adjunction.homEquiv_unit, F.map_smul, Linear.comp_smul] }
  rw [e.finrank_eq, (hd (F.obj (L j))).some.finrank_hom_comm o hs h0 i]

/-- Projections and inclusions that exhibit every `F (L i)` as the direct sum of the `L j` with
an edge from `i`, for a graph without multiple edges; `adj i j` is the number of edges. -/
structure EdgeBasis (k : Type w) [Field k] [Linear k M] (F : M ⥤ M) (L : I → M) [Fintype I]
    (adj : I → I → ℕ) where
  /-- The projection of an edge. -/
  proj : ∀ i j, F.obj (L i) ⟶ L j
  /-- The inclusion of an edge. -/
  incl : ∀ i j, L j ⟶ F.obj (L i)
  /-- An inclusion is a section of the projection, and both vanish off the edges. -/
  incl_proj : ∀ i j, incl i j ≫ proj i j = (adj i j : k) • 𝟙 (L j)
  /-- The inclusions and projections exhaust `F (L i)`. -/
  sum_proj_incl : ∀ i, ∑ j, proj i j ≫ incl i j = 𝟙 (F.obj (L i))

/-- An edge basis exists when there are no multiple edges. -/
theorem exists_edgeBasis [Fintype I] (o : HomOrthogonal L)
    (hs : ∀ i (f : L i ⟶ L i), ∃ c : k, f = c • 𝟙 (L i)) (h0 : ∀ i, 𝟙 (L i) ≠ 0)
    (hd : ∀ Z : M, Nonempty (Decomposition L Z))
    (hG : ∀ i j, Module.finrank k (F.obj (L i) ⟶ L j) ≤ 1) :
    Nonempty (EdgeBasis k F L fun i j => Module.finrank k (F.obj (L i) ⟶ L j)) := by
  classical
  let D := fun i => (hd (F.obj (L i))).some
  have hcard : ∀ i j,
      Module.finrank k (F.obj (L i) ⟶ L j) = Fintype.card {a // (D i).idx a = j} :=
    fun i j => (D i).finrank_hom_to o hs h0 j
  have hsub : ∀ i j, Subsingleton {a // (D i).idx a = j} := fun i j =>
    Fintype.card_le_one_iff_subsingleton.1 (hcard i j ▸ hG i j)
  refine ⟨{ proj := fun i j => ∑ a, (D i).proj j a
            incl := fun i j => ∑ a, (D i).incl j a
            incl_proj := fun i j => ?_
            sum_proj_incl := fun i => ?_ }⟩
  · have := hsub i j
    rw [Preadditive.sum_comp, hcard i j]
    rw [Finset.sum_congr rfl fun a _ => show (D i).incl j a ≫ ∑ b, (D i).proj j b = 𝟙 (L j) by
      rw [Fintype.sum_subsingleton _ a, (D i).incl_proj, if_pos rfl]]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  · conv_rhs => rw [← (D i).sum_proj_incl]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hsub i j
    rw [Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_subsingleton _ a]

namespace EdgeBasis

variable [Fintype I] {G : I → I → ℕ} (B : EdgeBasis k F L G)
  (hs : ∀ i (f : L i ⟶ L i), ∃ c : k, f = c • 𝟙 (L i)) (adj : F ⊣ F)

/-- The coefficient of the unit on an edge and its opposite. -/
noncomputable def cupCoeff (i j : I) : k :=
  scalar hs i (adj.unit.app (L i) ≫ F.map (B.proj i j) ≫ B.proj j i)

/-- The coefficient of the counit on an edge and its opposite. -/
noncomputable def capCoeff (i j : I) : k :=
  scalar hs i (B.incl j i ≫ F.map (B.incl i j) ≫ adj.counit.app (L i))

/-- The unit followed by the projection of an edge is the coefficient times the inclusion of the
opposite edge. -/
theorem unit_map_proj (o : HomOrthogonal L) (i j : I) :
    adj.unit.app (L i) ≫ F.map (B.proj i j) = B.cupCoeff hs adj i j • B.incl j i := by
  calc adj.unit.app (L i) ≫ F.map (B.proj i j)
      = ∑ l, (adj.unit.app (L i) ≫ F.map (B.proj i j) ≫ B.proj j l) ≫ B.incl j l := by
        simp only [Category.assoc, ← Preadditive.comp_sum, B.sum_proj_incl, Category.comp_id]
    _ = (adj.unit.app (L i) ≫ F.map (B.proj i j) ≫ B.proj j i) ≫ B.incl j i := by
        refine Finset.sum_eq_single i (fun l _ hl => ?_) (fun h => (h (Finset.mem_univ i)).elim)
        rw [o.eq_zero (Ne.symm hl) (adj.unit.app (L i) ≫ F.map (B.proj i j) ≫ B.proj j l),
          Limits.zero_comp]
    _ = (B.cupCoeff hs adj i j • 𝟙 (L i)) ≫ B.incl j i :=
        congrArg (· ≫ B.incl j i) (scalar_smul_id hs i _).symm
    _ = _ := by rw [Linear.smul_comp, Category.id_comp]

/-- The triangle identity on an edge. -/
theorem cupCoeff_mul_capCoeff [F.Linear k] (o : HomOrthogonal L) (h0 : ∀ i, 𝟙 (L i) ≠ 0)
    (i j : I) : B.cupCoeff hs adj i j * B.capCoeff hs adj j i = G i j := by
  have h : (G i j : k) • 𝟙 (L j) =
      (B.cupCoeff hs adj i j * B.capCoeff hs adj j i) • 𝟙 (L j) :=
    calc (G i j : k) • 𝟙 (L j)
        = B.incl i j ≫ B.proj i j := (B.incl_proj i j).symm
      _ = B.incl i j ≫ (F.map (adj.unit.app (L i)) ≫ adj.counit.app (F.obj (L i))) ≫
            B.proj i j := by rw [adj.left_triangle_components, Category.id_comp]
      _ = B.incl i j ≫ F.map (adj.unit.app (L i) ≫ F.map (B.proj i j)) ≫
            adj.counit.app (L j) := by
          rw [Category.assoc, F.map_comp, Category.assoc]
          exact congrArg (fun f => B.incl i j ≫ F.map (adj.unit.app (L i)) ≫ f)
            (adj.counit_naturality (B.proj i j)).symm
      _ = B.cupCoeff hs adj i j • (B.incl i j ≫ F.map (B.incl j i) ≫ adj.counit.app (L j)) := by
          rw [B.unit_map_proj hs adj o, F.map_smul, Linear.smul_comp, Linear.comp_smul]
      _ = _ := by rw [mul_smul, capCoeff, scalar_smul_id]
  exact (scalar_eq hs (h0 j) h).symm.trans (scalar_eq hs (h0 j) rfl)

/-- The loop at a vertex is the sum over its edges of the products of the coefficients. -/
theorem sum_cupCoeff_mul_capCoeff [F.Additive] [F.Linear k] (o : HomOrthogonal L)
    (h0 : ∀ i, 𝟙 (L i) ≠ 0) {δ : k} (i : I)
    (hδ : adj.unit.app (L i) ≫ adj.counit.app (L i) = δ • 𝟙 (L i)) :
    ∑ j, B.cupCoeff hs adj i j * B.capCoeff hs adj i j = δ := by
  have h : δ • 𝟙 (L i) =
      (∑ j, B.cupCoeff hs adj i j * B.capCoeff hs adj i j) • 𝟙 (L i) := by
    rw [← hδ, Finset.sum_smul]
    calc adj.unit.app (L i) ≫ adj.counit.app (L i)
        = ∑ j, (adj.unit.app (L i) ≫ F.map (B.proj i j)) ≫ F.map (B.incl i j) ≫
            adj.counit.app (L i) := by
          simp only [Category.assoc, ← F.map_comp_assoc, ← Preadditive.comp_sum,
            ← Preadditive.sum_comp, ← F.map_sum, B.sum_proj_incl, F.map_id]
          exact congrArg (adj.unit.app (L i) ≫ ·) (Category.id_comp _).symm
      _ = _ := Finset.sum_congr rfl fun j _ => by
          rw [B.unit_map_proj hs adj o, Linear.smul_comp, mul_smul, capCoeff, scalar_smul_id]
  exact (scalar_eq hs (h0 i) h).symm.trans (scalar_eq hs (h0 i) rfl)

end EdgeBasis

/-- A linear self-adjoint endofunctor without multiple edges gives numbers on the edges that
multiply to `1` with those on the opposite edges, are `1` on loops and add up to the loop value
at every vertex. -/
theorem exists_edgeRatio [Fintype I] [F.Additive] [F.Linear k] (adj : F ⊣ F)
    (o : HomOrthogonal L) (hs : ∀ i (f : L i ⟶ L i), ∃ c : k, f = c • 𝟙 (L i))
    (h0 : ∀ i, 𝟙 (L i) ≠ 0) (hd : ∀ Z : M, Nonempty (Decomposition L Z))
    (hG : ∀ i j, Module.finrank k (F.obj (L i) ⟶ L j) ≤ 1) {δ : k}
    (hδ : ∀ i, adj.unit.app (L i) ≫ adj.counit.app (L i) = δ • 𝟙 (L i)) :
    ∃ r : I → I → k,
      (∀ i j, Module.finrank k (F.obj (L i) ⟶ L j) = 1 → r i j * r j i = 1) ∧
      (∀ i, Module.finrank k (F.obj (L i) ⟶ L i) = 1 → r i i = 1) ∧
        ∀ i, ∑ j, (Module.finrank k (F.obj (L i) ⟶ L j) : k) * r i j = δ := by
  obtain ⟨B⟩ := exists_edgeBasis o hs h0 hd hG
  refine ⟨fun i j => B.cupCoeff hs adj i j * B.capCoeff hs adj i j, fun i j h => ?_,
    fun i h => (B.cupCoeff_mul_capCoeff hs adj o h0 i i).trans (by simp [h]), fun i => ?_⟩
  · have h1 := B.cupCoeff_mul_capCoeff hs adj o h0 i j
    have h2 := B.cupCoeff_mul_capCoeff hs adj o h0 j i
    simp only [h] at h1
    simp only [finrank_map_comm adj o hs h0 hd j i, h] at h2
    rw [mul_mul_mul_comm, mul_comm (B.capCoeff hs adj i j), ← mul_mul_mul_comm, h1, h2]
    simp
  · rw [← B.sum_cupCoeff_mul_capCoeff hs adj o h0 i (hδ i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hG i j) with h | h
    · have h1 := B.cupCoeff_mul_capCoeff hs adj o h0 i j
      simp only [h, Nat.cast_zero] at h1
      have hp : B.proj i j = 0 := by
        have : Subsingleton (F.obj (L i) ⟶ L j) := by
          classical
          let D := (hd (F.obj (L i))).some
          have : IsEmpty {a // D.idx a = j} :=
            Fintype.card_eq_zero_iff.1 ((D.finrank_hom_to o hs h0 j).symm.trans h)
          refine ⟨fun f g => ?_⟩
          rw [← D.total_comp f, ← D.total_comp g]
          refine Finset.sum_congr rfl fun a _ => ?_
          have ha : D.idx a ≠ j := fun e => isEmptyElim (⟨a, e⟩ : {a // D.idx a = j})
          rw [o.eq_zero ha (D.ι a ≫ f), o.eq_zero ha (D.ι a ≫ g)]
        exact Subsingleton.elim _ _
      have hc : B.cupCoeff hs adj i j = 0 := by
        rw [EdgeBasis.cupCoeff, hp, F.map_zero, Limits.zero_comp, Limits.comp_zero,
          scalar_zero hs (h0 i)]
      rw [hc, zero_mul, h, Nat.cast_zero, zero_mul]
    · rw [h, Nat.cast_one, one_mul]

end TensorCat.Ostrik
