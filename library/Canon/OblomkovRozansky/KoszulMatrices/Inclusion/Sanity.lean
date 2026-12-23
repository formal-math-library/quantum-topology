/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Induction
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Twist
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FullInduction
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandValue
import Canon.FurtherTheory.OblomkovRozansky.KnorrerFunctor.Sanity
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.OriginPoint
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.RightAdjoint
import Canon.Lemmas.OblomkovRozansky.UnitLaw
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KoszulComplexUnique
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandWord

/-!
# Tests of the push-forward and the inclusion functor

* The values of the push-forward have the form of p. 60: the exterior powers with values in the
  factorization, with a generator `θ_lk` for each entry `g_lk` below the diagonal blocks.  The
  subgroups `P_k` with the potential of p. 59 are a case.
* It is left adjoint to the restriction, so it does not depend on the choices.
* The right adjoint is the same functor, up to a character and the parity.
* From the whole space it changes nothing.
* The inclusion functor is the push-forward `j_* Π^*` of p. 70.  The value for no strands is the
  factorization `C_∥` of the straight strands.
* The Knörrer functors carry it to the inclusion functor of the full spaces.
* The inclusion of all strands is the identity.
* Its value has the same form, with a generator `θ_lk` for each entry `g_lk` below the diagonal that
  is not in the block.  Every Koszul complex of this form is the value.
* The matrix of a factorization gets the rows `[g_lk | β]` for the pairs of strands that are not in
  the block.  So the value for no strands has the rows of the unit, and the value on the crossing of
  two strands has one row of another kind.
* The inclusion functor commutes with twists by characters.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open scoped TensorProduct

namespace FurtherTheory.InclusionSanity

/-- **The formula.**  The value on `M` has the form `M̃ ⊗ K(g₋₋)` of p. 60.  It consists of the
exterior powers with values in `M`, on a generator `θ_lk` for each entry `g_lk` below the diagonal
blocks, and `1` is even and invariant.  The differential is that of `M̃`, which extends `M`, with
the multiplication by `∑ g_lk θ_lk`, up to terms that lower the degree in the generators. -/
theorem push_formula : ∀ {n : ℕ} {F : (reducedSpace n).Point → ℂ} (hF) {b : Fin n → ℕ}
    (hb : Monotone b)
    (M : MixedFactorization (parabolicSpace b hb) fun z => F ((parabolicInclusion b hb).toFun z)),
    ∃ (K : MixedFactorization (reducedSpace n) F)
      (e : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] K.carrier)
      (D : ReducedPoint n → M.carrier →ₗ[ℂ] M.carrier),
      Nonempty ((parabolicPushForward hF hb).obj ((Quotient.functor _).obj M) ≅
        (Quotient.functor _).obj K) ∧
      (∀ g v, K.rep g (e (1 ⊗ₜ v)) = e (1 ⊗ₜ M.rep g v)) ∧
      (∀ v, K.sign (e (1 ⊗ₜ v)) = e (1 ⊗ₜ M.sign v)) ∧
      (∀ z : (parabolicSpace b hb).Point, D z.1 = M.diff ∅ z) ∧
      ∀ (z : ReducedPoint n) (d : ℕ), ∀ ω ∈ ⋀[ℂ]^d (outerRoots b → ℂ), ∀ v,
        K.diff ∅ z (e (ω ⊗ₜ v)) - e (CliffordAlgebra.involute ω ⊗ₜ D z v +
          (ExteriorAlgebra.ι ℂ (fun k => z.g.val k.1.col k.1.row) * ω) ⊗ₜ v) ∈ exteriorLT e d := by
  intro n F hF b hb M
  let H := exists_pushForward hF hb ((Quotient.functor _).obj M)
  obtain ⟨e, hr, hs, ⟨D, hD, hD'⟩, -⟩ := H.choose_spec
  exact ⟨H.choose, e, D, ⟨Iso.refl _⟩,
    fun g v => (hr g 1 v).trans (congrArg (fun ω => e (ω ⊗ₜ _)) (map_one _)),
    fun v => (hs 1 v).trans (congrArg (fun ω => e (ω ⊗ₜ _)) (map_one _)), hD, hD'⟩

/-- **The maximal parabolic subgroups.**  For the subgroup `P_k` and the potential `W̄` of p. 59,
the values have this form, with a generator `θ_lk` for each entry of the block that vanishes on
`P_k`. -/
theorem push_maximal : ∀ (n k : ℕ) (b : Fin n → ℕ), (∀ i, b i = if (i : ℕ) < k then 0 else 1) →
    ∃ hb : Monotone b,
      (∀ z : ReducedPoint n, z ∈ parabolicLocus b hb ↔
        ∀ i j : Fin n, k ≤ i → (j : ℕ) < k → z.g.val i j = 0) ∧
      (∀ r, r ∈ outerRoots b ↔ k ≤ r.col ∧ (r.row : ℕ) < k) ∧
      ∀ M : MixedFactorization (parabolicSpace b hb)
          fun z => reducedPotential n ((parabolicInclusion b hb).toFun z),
        ∃ (K : MixedFactorization (reducedSpace n) (reducedPotential n))
          (e : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] K.carrier)
          (D : ReducedPoint n → M.carrier →ₗ[ℂ] M.carrier),
          Nonempty ((parabolicPushForward (Submodule.mem_span_singleton_self _) hb).obj
            ((Quotient.functor _).obj M) ≅ (Quotient.functor _).obj K) ∧
          (∀ z : (parabolicSpace b hb).Point, D z.1 = M.diff ∅ z) ∧
          ∀ (z : ReducedPoint n) (d : ℕ), ∀ ω ∈ ⋀[ℂ]^d (outerRoots b → ℂ), ∀ v,
            K.diff ∅ z (e (ω ⊗ₜ v)) - e (CliffordAlgebra.involute ω ⊗ₜ D z v +
              (ExteriorAlgebra.ι ℂ (fun r => z.g.val r.1.col r.1.row) * ω) ⊗ₜ v) ∈
                exteriorLT e d := by
  intro n k b hk
  have h (i j : Fin n) : b j < b i ↔ k ≤ i ∧ (j : ℕ) < k := by
    rw [hk, hk]
    split_ifs <;> omega
  have hb : Monotone b := fun i j hij =>
    not_lt.1 fun e => ((h i j).1 e).2.not_ge (((h i j).1 e).1.trans hij)
  refine ⟨hb, fun z => ⟨fun hz i j hi hj => hz ((h i j).2 ⟨hi, hj⟩), fun hz i j hij =>
    hz i j ((h i j).1 hij).1 ((h i j).1 hij).2⟩, fun r => (Finset.mem_filter_univ r).trans (h _ _),
      fun M => ?_⟩
  obtain ⟨K, e, D, hK, -, -, hD⟩ := push_formula (Submodule.mem_span_singleton_self _) hb M
  exact ⟨K, e, D, hK, hD⟩

/-- **Maps.**  A map from the push-forward is the same as one from the factorization to the
restriction. -/
theorem push_adjunction : ∀ {n : ℕ} {F : (reducedSpace n).Point → ℂ} (hF) {b : Fin n → ℕ}
    (hb : Monotone b), Nonempty (parabolicPushForward (F := F) hF hb ⊣
      (parabolicInclusion b hb).pullbackHomotopy) :=
  fun hF _ hb => ⟨pushForwardAdjunction hF hb⟩

/-- **Choices.**  All products of this form are isomorphic to the value, and the value on a map `φ`
is then each map `f` of the products with `f(1 ⊗ v) = 1 ⊗ φ(v)`, where `g` is in the subgroup. -/
theorem push_unique : ∀ {n : ℕ} {F : (reducedSpace n).Point → ℂ} (hF) {b : Fin n → ℕ}
    (hb : Monotone b),
    ∃ i : ∀ {M : MixedFactorization (parabolicSpace b hb) fun z =>
          F ((parabolicInclusion b hb).toFun z)} {K : MixedFactorization (reducedSpace n) F}
        {e : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] K.carrier},
        IsKoszulComplex e → ((parabolicPushForward hF hb).obj ((Quotient.functor _).obj M) ≅
          (Quotient.functor _).obj K),
      ∀ {M M' K K' e e'} (he : IsKoszulComplex (M := M) (K := K) e)
        (he' : IsKoszulComplex (M := M') (K := K') e') (φ : M ⟶ M') (f : K ⟶ K'),
        (∀ T (z : (parabolicSpace b hb).Point) v,
          f.field T z.1 (e (1 ⊗ₜ v)) = e' (1 ⊗ₜ φ.field T z v)) →
        (parabolicPushForward hF hb).map ((Quotient.functor _).map φ) ≫ (i he').hom =
          (i he).hom ≫ (Quotient.functor _).map f := by
  intro n F hF b hb
  have H (M) := isKoszulComplex_pushGens hF hb ((Quotient.functor _).obj M)
  refine ⟨fun he => ((H _).exists_iso he (mem_ring_of_mem_span hF)).choose,
    fun {M M' K K' e e'} he he' φ f hf => (bijective_pushInclusion_comp hF hb _ _).1 ?_⟩
  have h := ((H M).exists_iso he (mem_ring_of_mem_span hF)).choose_spec
  have h' := ((H M').exists_iso he' (mem_ring_of_mem_span hF)).choose_spec
  have hφ := pushInclusion_map hF (hb := hb) ((Quotient.functor _).map φ)
  have hf := congrArg (Quotient.functor (EquivariantFactorization.homotopicOf true)).map
    (he.hom_comp_pullbackMap he' hf)
  rw [Functor.map_comp, Functor.map_comp] at hf
  refine (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans (Eq.trans ?_
    (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hφ).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (hf.symm.trans
      ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))))))

/-- **One block.**  The push-forward from the whole space changes nothing. -/
theorem push_all : ∀ {n : ℕ} {F : (reducedSpace n).Point → ℂ} (hF) {b : Fin n → ℕ}
    (hb : Monotone b), (∀ i j, b i = b j) → Nonempty ((parabolicInclusion b hb).pullbackHomotopy ⋙
      parabolicPushForward (F := F) hF hb ≅ 𝟭 _) := by
  intro n F hF b hb h
  let e := wholeEquivalence (reducedSpace n) (V := parabolicLocus b hb)
    (fun _ i j hij => absurd (h i j) hij.ne') F
  exact ⟨Functor.isoWhiskerLeft e.functor ((pushForwardAdjunction hF hb).leftAdjointUniq
    e.symm.toAdjunction) ≪≫ e.unitIso.symm⟩

/-- **The right adjoint.**  The push-forward that is right adjoint to the restriction is the same
functor, up to a character and the parity. -/
theorem push_rightAdjoint : ∀ {n : ℕ} {F : (reducedSpace n).Point → ℂ} (hF) {b : Fin n → ℕ}
    (hb : Monotone b), ∃ (χ : EquivGroup Unit n 2 →* ℂˣ)
      (hχ : (fun g => (χ g : ℂ)) ∈ equivGroupRing unitFunctions n 2) (p : ℕ)
      (R : LargeHomotopyCategory (split := false) (parabolicSpace b hb)
          (fun z => F ((parabolicInclusion b hb).toFun z)) ⥤
        LargeHomotopyCategory (split := false) (reducedSpace n) F),
      Nonempty ((parabolicInclusion b hb).pullbackHomotopy ⊣ R) ∧
      Nonempty (parabolicPushForward hF hb ≅
        (characterTwistHomotopy χ hχ ⋙ shiftParityHomotopy p) ⋙ R) := by
  intro n F hF b hb
  obtain ⟨χ, p, H⟩ := exists_hasTwistedAdjoints_lowerLocus _ (isWideClosed_outerRoots hb)
  obtain ⟨hχ, H⟩ := H.of_eq (lowerLocus_outerRoots hb)
  obtain ⟨R, hR, ⟨a⟩⟩ := H F (mem_ring_of_mem_span hF) (smul_of_mem_span hF)
  have hχ' : (fun g => (χ⁻¹ g : ℂ)) ∈ equivGroupRing unitFunctions n 2 := by
    simpa using inv_mem_equivGroupRing (fun _ _ => Algebra.mem_top) hχ
  let E := twistEquivalence (fun z => F ((parabolicInclusion b hb).toFun z)) hχ hχ' p
  exact ⟨χ, hχ, p, R, hR, ⟨(pushForwardAdjunction hF hb).leftAdjointUniq
    ((E.toAdjunction.comp a).ofNatIsoRight (Functor.isoWhiskerLeft _ E.unitIso.symm))⟩⟩

/-- **Pullback and push-forward.**  The functor is `j_* Π^*`, as on p. 70, where `j` is the
inclusion of the points with `g` upper triangular but for the block, and `Π` is the projection to
the block. -/
theorem inclusion_pullback : ∀ {a r n : ℕ} (h : a + r ≤ n),
    Nonempty (inclusionFunctor h ≅ blockPullback h ⋙
      parabolicPushForward neg_reducedPotential_mem_span (monotone_blockLabel a r)) :=
  nonempty_inclusionFunctor_iso

open FurtherNotions.OblomkovRozansky in
/-- **The full spaces.**  As on p. 67, the functor comes from that of the full spaces `𝒳_2°`: the
Knörrer functors carry it to `F ↦ ind_{k,m}(C_∥ ⊠ F ⊠ C_∥)`.  There `ind_{k,m}` is the direct image
`push`, the right adjoint of the restriction to the points `(X, g, Y₁, Y₂)` with `X` and `g` block
upper triangular for the three blocks, up to a character and the parity. -/
theorem inclusion_knorrer : ∀ {a r n : ℕ} (h : a + r ≤ n), ∃ push,
    Nonempty (fullRestriction a r n ⊣ push) ∧
    Nonempty (inclusionFunctor h ⋙ sliceKnorrer n ≅ sliceKnorrer r ⋙ fullInd h push) :=
  fun h => (nonempty_fullInclusion h).elim fun J =>
    ⟨J.push, ⟨J.adj⟩, nonempty_sliceKnorrer_inclusion_iso_fullInd h J.adj⟩

/-- **No strands.**  The value is the factorization `C_∥` of the straight strands. -/
theorem inclusion_none : ∀ n : ℕ,
    Nonempty ((inclusionFunctor (a := 0) n.zero_le).obj ((Quotient.functor _).obj noStrands) ≅
      (parabolicPushForward neg_reducedPotential_mem_span Fin.val_strictMono.monotone).obj
        ((Quotient.functor _).obj (borelLine n))) :=
  nonempty_inclusion_noStrands

/-- **All strands.**  Their inclusion changes nothing. -/
theorem inclusion_all : ∀ (n : ℕ) (h : 0 + n ≤ n), Nonempty (inclusionFunctor h ≅ 𝟭 _) :=
  fun _ h => nonempty_inclusion_all h

/-- **The formula.**  The value on `M` has the form `M̃ ⊗ K(g₋₋)` of p. 60.  It consists of the
exterior powers with values in `M`, on the generators `θ_lk` for the pairs of strands that are not
both in the block, and `1` is even and invariant.  The differential is that of `M̃`, which extends
`M`, with the multiplication by `∑ g_lk θ_lk`, up to terms that lower the degree in the
generators. -/
theorem inclusion_push : ∀ {a r n : ℕ} (h : a + r ≤ n)
    (M : MixedFactorization (reducedSpace r) fun z => -reducedPotential r z),
    ∃ (K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
      (e : ExteriorAlgebra ℂ (outerRoots (n := n) (blockLabel a r) → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ]
        K.carrier) (D : ReducedPoint n → M.carrier →ₗ[ℂ] M.carrier),
      Nonempty ((inclusionFunctor h).obj ((Quotient.functor _).obj M) ≅
        (Quotient.functor _).obj K) ∧
      (∀ k, k ∈ outerRoots (n := n) (blockLabel a r) ↔ ¬(a ≤ k.row ∧ (k.col : ℕ) < a + r)) ∧
      (∀ g v, K.rep g (e (1 ⊗ₜ v)) = e (1 ⊗ₜ M.rep (blockHom Unit 2 h g) v)) ∧
      (∀ v, K.sign (e (1 ⊗ₜ v)) = e (1 ⊗ₜ M.sign v)) ∧
      (∀ z : (blockSpace a r n).Point, D z.1 = M.diff ∅ (blockPoint h z)) ∧
      ∀ (z : ReducedPoint n) (d : ℕ), ∀ ω ∈ ⋀[ℂ]^d (outerRoots (blockLabel a r) → ℂ), ∀ v,
        K.diff ∅ z (e (ω ⊗ₜ v)) - e (CliffordAlgebra.involute ω ⊗ₜ D z v +
          (ExteriorAlgebra.ι ℂ (fun k => z.g.val k.1.col k.1.row) * ω) ⊗ₜ v) ∈ exteriorLT e d := by
  intro a r n h M
  obtain ⟨K, e, D, hK, hr, hs, hD, hD'⟩ := push_formula neg_reducedPotential_mem_span
    (monotone_blockLabel a r) (blockPullbackObj h M)
  obtain ⟨f⟩ := inclusion_pullback h
  exact ⟨K, e, D, hK.map (f.app _ ≪≫ ·), fun k => mem_outerRoots_blockLabel, hr, hs,
    fun z => (hD z).trans (diff_blockPullbackObj h M z), hD'⟩

/-- **The value.**  Every Koszul complex with values in the pullback of a factorization, by the
entries outside the block, is the value on this factorization. -/
theorem inclusion_koszul : ∀ {a r n : ℕ} (h : a + r ≤ n)
    (M : MixedFactorization (reducedSpace r) fun z => -reducedPotential r z)
    {K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
    {e : ExteriorAlgebra ℂ (outerRoots (blockLabel a r) → ℂ) ⊗[ℂ] (blockPullbackObj h M).carrier
      ≃ₗ[ℂ] K.carrier}, IsKoszulComplex e →
      Nonempty ((inclusionFunctor h).obj ((Quotient.functor _).obj M) ≅
        (Quotient.functor _).obj K) :=
  fun h _ _ _ he => (inclusion_pullback h).map fun f =>
    f.app _ ≪≫ (push_unique neg_reducedPotential_mem_span (monotone_blockLabel _ _)).choose he

/-- **Rows.**  A Koszul matrix gets the rows `[g_lk | β]` for the pairs of strands that are not in
the block. -/
theorem inclusion_rows : ∀ {a r n : ℕ} (h : a + r ≤ n)
    {α β : Root r 1 → (reducedSpace r).Point → ℂ} {w : Root r 1 → StrongGroup Unit r 2 → ℂˣ}
    {M : MixedFactorization (reducedSpace r) fun z => -reducedPotential r z},
    KoszulPresentation α β (weightAction w) M →
    ∃ (K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
      (A B : Root n 1 → ReducedPoint n → ℂ) (w' : Root n 1 → StrongGroup Unit n 2 → ℂˣ),
      Nonempty ((inclusionFunctor h).obj ((Quotient.functor _).obj M) ≅
        (Quotient.functor _).obj K) ∧
      Nonempty (KoszulPresentation A B (weightAction w') K) ∧
      ∀ k : Root n 1, ¬(a ≤ k.row ∧ (k.col : ℕ) < a + r) →
        A k = fun z => z.g.val k.col k.row := by
  intro a r n h α β w M P
  obtain ⟨K, A, B, w', hK, hP, h₁, -⟩ := exists_inclusion_value h P (fun k : Empty => k.elim)
    (fun k => k.elim) linearIndependent_empty_type
  exact ⟨K, A, B, w', hK, hP, fun k hk => h₁ k fun e => hk ((mem_range_blockRoot h).1 e)⟩

/-- **The crossing.**  The matrix of the crossing of two strands, on p. 67, keeps its row for the
strands `i` and `i + 1`; there `1 / Δ` is a minor of `g⁻¹`. -/
theorem inclusion_crossing : ∀ {n : ℕ} (i : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ n),
    let p := leftStrand i
    let q := rightStrand i
    ∃ (K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z)
      (A B : Root n 1 → ReducedPoint n → ℂ) (w : Root n 1 → StrongGroup Unit n 2 → ℂˣ),
      Nonempty ((inclusionFunctor h).obj ((Quotient.functor _).obj reducedCrossing) ≅
        (Quotient.functor _).obj K) ∧
      Nonempty (KoszulPresentation A B (weightAction w) K) ∧
      ∀ k z, if k.row = p ∧ k.col = q then
          A k z = z.g.val q p * z.Y p q *
            ((z.g⁻¹).val p p * (z.g⁻¹).val q q - (z.g⁻¹).val p q * (z.g⁻¹).val q p) ∧
          B k z = z.g.val p p * (z.X p p - z.X q q) + z.g.val q p * z.X p q
        else A k z = z.g.val k.col k.row := by
  intro n i h p q
  obtain ⟨K, A, B, w, e, P, hk⟩ := FurtherNotions.OblomkovRozansky.exists_inclusion_reducedCrossing i
  refine ⟨K, A, B, w, e, P, fun k z => ?_⟩
  have hk := hk k
  split_ifs at hk ⊢
  · rw [hk.1, hk.2]
    exact ⟨FurtherNotions.KnorrerMatrix.onSlice_crossingColumn i z,
      FurtherNotions.KnorrerMatrix.onSlice_crossingRow i z⟩
  · exact congrFun hk z

/-- **Twists.**  The functor commutes with twists by a character. -/
theorem inclusion_twist : ∀ {a r n : ℕ} (h : a + r ≤ n) {χ : EquivGroup Unit r 2 →* ℂˣ} (hχ)
    {ψ : EquivGroup Unit n 2 →* ℂˣ} (hψ), (∀ g, ψ g = χ (blockHom Unit 2 h g)) → ∀ X,
    Nonempty ((inclusionFunctor h).obj ((characterTwistHomotopy χ hχ).obj X) ≅
      (characterTwistHomotopy ψ hψ).obj ((inclusionFunctor h).obj X)) :=
  fun h _ hχ _ hψ e X => nonempty_inclusion_twist h hχ hψ e X

end FurtherTheory.InclusionSanity

end
