/-
Products of orientations in terms of bases adapted to the exact sequence of a triple.
-/
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.BaseValue
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.ExactBases
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.TripleGluing

/-!
# Products of orientations in terms of bases

A subspace of a pair gives a short exact sequence of complexes of functions on points and paths. Its
long exact sequence is that of the triple, and the product of two orientations is determined by its
value at bases adapted to it.

## Main statements

* `StatementNotions.OpenModuli.IsProduct.baseValue_eq`
* `StatementNotions.OpenModuli.isProduct_toPair_iff`
-/

open AlgebraicTopology Set Function DetCohomology Module SingularSimplex

universe u v

noncomputable section

namespace StatementNotions.OpenModuli

section Value

variable {R : Type u} [CommRing R] {M₀ M₁ N₀ N₁ P₀ P₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [AddCommGroup P₀] [AddCommGroup P₁] [Module R M₀]
  [Module R M₁] [Module R N₀] [Module R N₁] [Module R P₀] [Module R P₁] {d' : N₀ →ₗ[R] N₁}
  {d : M₀ →ₗ[R] M₁} {d'' : P₀ →ₗ[R] P₁} {α : Square d' d} {β : Square d d''} {ω' : detLine d'}
  {ω'' : detLine d''} {ω : detLine d} {p q r s t : ℕ}

/-- The exchange of two blocks of a basis multiplies the values by a sign. -/
theorem baseValue_reindex_flip (ω : detLine d) (b : Basis (Fin (r + q)) R (LinearMap.ker d))
    (c : Basis (Fin p) R (M₁ ⧸ LinearMap.range d)) :
    baseValue ω (b.reindex finAddFlip) c = (-1) ^ (q * r) * baseValue ω b c := by
  let v := surjInv (LinearMap.range d).mkQ_surjective ∘ c
  have hv : ∀ i, (LinearMap.range d).mkQ (v i) = c i := fun _ => surjInv_eq _ _
  refine (detLine_apply_perm ω (a := ⟨basisApprox b v, isQuis_basisApprox b c hv⟩)
    (b := ⟨basisApprox (b.reindex finAddFlip) v, isQuis_basisApprox _ c hv⟩) (swapSum q r)
    (Equiv.refl _) (Nat.add_comm _ _) rfl rfl (fun x => ?_) fun _ => rfl).trans ?_
  · change ((b.reindex finAddFlip).equivFun.symm (x ∘ swapSum q r) : M₀) = b.equivFun.symm x
    congr 1
    rw [Basis.equivFun_symm_apply, Basis.equivFun_symm_apply]
    refine Fintype.sum_equiv (swapSum q r) _ _ fun i => ?_
    rw [Basis.reindex_apply]
    rfl
  · rw [sign_swapSum, show ((Equiv.refl (Fin p)).trans (finCongr rfl)) = 1 from rfl,
      Equiv.Perm.sign_one, Units.val_one, Int.cast_one, mul_one]
    simp [baseValue, v]

/-- The value of a product at bases adapted to the long exact sequence of cohomology groups. -/
theorem IsProduct.baseValue_eq (hω : IsProduct α β ω' ω'' ω) (h : IsShortExact α β)
    {x : Basis (Fin p) R (LinearMap.ker d')} {x' : Basis (Fin (r + s)) R (N₁ ⧸ LinearMap.range d')}
    {y : Basis (Fin (r + q)) R (LinearMap.ker d'')}
    {y' : Basis (Fin t) R (P₁ ⧸ LinearMap.range d'')}
    {z : Basis (Fin (p + q)) R (LinearMap.ker d)}
    {z' : Basis (Fin (s + t)) R (M₁ ⧸ LinearMap.range d)}
    (h₁ : ∀ i, α.φ₀ (x i) = z (i.castAdd q))
    (h₂ : ∀ i : Fin q, β.φ₀ (z (i.natAdd p)) = y (i.natAdd r))
    (h₃ : ∀ i : Fin r, ∃ m n, β.φ₀ m = y (i.castAdd q) ∧ d m = α.φ₁ n ∧
      (LinearMap.range d').mkQ n = x' (i.castAdd s))
    (h₄ : ∀ i : Fin s, ∃ n, (LinearMap.range d').mkQ n = x' (i.natAdd r) ∧
      (LinearMap.range d).mkQ (α.φ₁ n) = z' (i.castAdd t))
    (h₅ : ∀ i, ∃ m, (LinearMap.range d).mkQ m = z' (i.natAdd s) ∧
      (LinearMap.range d'').mkQ (β.φ₁ m) = y' i) :
    baseValue ω z z' = (-1) ^ (s * (q + t)) * baseValue ω' x x' * baseValue ω'' y y' := by
  choose m n hm hd hn using h₃
  choose n' hn' hα using h₄
  choose k hk hβ using h₅
  have hv' (i) : (LinearMap.range d').mkQ (Fin.append n n' i) = x' i := by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, hn]
    | right i => rw [Fin.append_right, hn']
  have hv (i) : (LinearMap.range d).mkQ (Fin.append (fun i => α.φ₁ (n' i)) k i) = z' i := by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, hα]
    | right i => rw [Fin.append_right, hk]
  have key := hω.apply_basisApprox h (b := y.reindex finAddFlip) (m := m)
    (isQuis_basisApprox x x' hv') (isQuis_basisApprox _ y' hβ) (isQuis_basisApprox z z' hv)
    (fun i => (h₁ i).symm) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [eval_basisApprox ω z z' hv, eval_basisApprox ω' x x' hv', eval_basisApprox ω'' _ y' hβ,
      baseValue_reindex_flip] at key
    have hs : (-1 : R) ^ (q * (r + s) + s * t) * (-1) ^ (q * r) = (-1) ^ (s * (q + t)) := by
      rw [← pow_add, show q * (r + s) + s * t + q * r = s * (q + t) + 2 * (q * r) by ring, pow_add,
        (even_two_mul _).neg_one_pow, mul_one]
    rw [key, ← hs]
    ring
  · rw [Basis.reindex_apply, (Equiv.symm_apply_eq _).2 (finAddFlip_apply_natAdd i r).symm]
    exact h₂ i
  · rw [Basis.reindex_apply, (Equiv.symm_apply_eq _).2 (finAddFlip_apply_castAdd i q).symm]
    exact hm i
  · rw [Fin.append_left, hd]
  · rw [Fin.append_left, Fin.append_right]
  · rw [Fin.append_right]

end Value

section Triple

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {C : Set Z} {j : C(Y, Z)}

/-- The connecting homomorphism of a triple in terms of functions on points and paths. -/
theorem exists_connecting
    (y : relativeCohomology ℤ ↥(C ∪ range j) ℤ (Subtype.val ⁻¹' C) 0) :
    ∃ m n, (tripleRight C j).φ₀ m = (relH0Equiv _ y).1 ∧
      relCoboundary C m = (tripleLeft C j).φ₁ n ∧ (LinearMap.range (relCoboundary _)).mkQ n =
        relH1Equiv _ (relativeCohomology.connecting ℤ ℤ (C ∪ range j) _ 0 y) := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨relFunctionsEquiv C ⟨_, extend_mem_relativeCochains ψ.2.1⟩,
    relCocyclesEquiv _ (relativeCocycleConnecting ℤ ℤ _ _ 0 ψ), ?_, ?_, rfl⟩
  · refine Subtype.ext (funext fun w => ?_)
    have h := congrFun (singularCochainMap_singularCochainExtend (R := ℤ) 0
      ((ContinuousMap.id Z).restrict (C ∪ range j)) (restrict_id_injective _) ψ.1) (vertexAt w)
    exact h
  · exact (relCocyclesEquiv_coboundary _ (singularCoboundaryTo_mem_relativeCocycles 1
      (extend_mem_relativeCochains ψ.2.1))).symm

variable {P : Orientation (relCoboundary (C ∪ range j))}
  {P' : Orientation (relCoboundary (Subtype.val ⁻¹' C : Set ↥(C ∪ range j)))}
  {Q : Orientation (relCoboundary C)}

/-- The value of a product at bases adapted to the exact sequence of a triple. -/
theorem toPair_eq_of_isProduct (h : IsShortExact (tripleLeft C j) (tripleRight C j))
    (hQ : IsProduct (tripleLeft C j) (tripleRight C j) P.toLine P'.toLine Q.toLine) {a b c d e : ℕ}
    {x : Basis (Fin a) ℤ (relativeCohomology ℤ Z ℤ (C ∪ range j) 0)}
    {x' : Basis (Fin (c + d)) ℤ (relativeCohomology ℤ Z ℤ (C ∪ range j) 1)}
    {y : Basis (Fin (c + b)) ℤ (relativeCohomology ℤ ↥(C ∪ range j) ℤ (Subtype.val ⁻¹' C) 0)}
    {y' : Basis (Fin e) ℤ (relativeCohomology ℤ ↥(C ∪ range j) ℤ (Subtype.val ⁻¹' C) 1)}
    {z : Basis (Fin (a + b)) ℤ (relativeCohomology ℤ Z ℤ C 0)}
    {z' : Basis (Fin (d + e)) ℤ (relativeCohomology ℤ Z ℤ C 1)}
    (h₁ : ∀ i, relativeCohomology.map ℤ ℤ 0 (.id Z) (fun _ hz => .inl hz) (x i) = z (i.castAdd b))
    (h₂ : ∀ i : Fin b, relativeCohomology.map ℤ ℤ 0 ((ContinuousMap.id Z).restrict (C ∪ range j))
      (mapsTo_preimage _ _) (z (i.natAdd a)) = y (i.natAdd c))
    (h₃ : ∀ i : Fin c, relativeCohomology.connecting ℤ ℤ _ _ 0 (y (i.castAdd b)) =
      x' (i.castAdd d))
    (h₄ : ∀ i : Fin d, relativeCohomology.map ℤ ℤ 1 (.id Z) (fun _ hz => .inl hz)
      (x' (i.natAdd c)) = z' (i.castAdd e))
    (h₅ : ∀ i, relativeCohomology.map ℤ ℤ 1 ((ContinuousMap.id Z).restrict (C ∪ range j))
      (mapsTo_preimage _ _) (z' (i.natAdd d)) = y' i) :
    Q.toPair.1 _ _ z z' =
      (-1) ^ (d * (b + e)) * P.toPair.1 _ _ x x' * P'.toPair.1 _ _ y y' := by
  refine Units.ext ((hQ.baseValue_eq h (x := x.map (relH0Equiv _)) (x' := x'.map (relH1Equiv _))
    (y := y.map (relH0Equiv _)) (y' := y'.map (relH1Equiv _)) (fun i => ?_) (fun i => ?_)
      (fun i => ?_) (fun i => ?_) fun i => ?_).trans ?_)
  · rw [Basis.map_apply, Basis.map_apply, ← h₁]
    exact (relH0Equiv_map _).symm
  · rw [Basis.map_apply, Basis.map_apply, ← h₂]
    exact (relH0Equiv_map _).symm
  · rw [Basis.map_apply, Basis.map_apply, ← h₃]
    exact exists_connecting _
  · rw [Basis.map_apply, Basis.map_apply, ← h₄]
    exact (Submodule.mkQ_surjective _ _).imp fun _ hn => ⟨hn, relH1Equiv_map hn⟩
  · rw [Basis.map_apply, Basis.map_apply, ← h₅]
    exact (Submodule.mkQ_surjective _ _).imp fun _ hn => ⟨hn, relH1Equiv_map hn⟩
  · simp [Orientation.toPair_apply]

/-- The exact sequence of a triple has adapted bases. -/
theorem exists_bases_of_triple (h : IsShortExact (tripleLeft C j) (tripleRight C j))
    (aP : Res (relCoboundary (C ∪ range j)))
    (aP' : Res (relCoboundary (Subtype.val ⁻¹' C : Set ↥(C ∪ range j))))
    (aQ : Res (relCoboundary C)) : ∃ (a b c d e : ℕ)
      (x : Basis (Fin a) ℤ (relativeCohomology ℤ Z ℤ (C ∪ range j) 0))
      (x' : Basis (Fin (c + d)) ℤ (relativeCohomology ℤ Z ℤ (C ∪ range j) 1))
      (y : Basis (Fin (c + b)) ℤ (relativeCohomology ℤ ↥(C ∪ range j) ℤ (Subtype.val ⁻¹' C) 0))
      (y' : Basis (Fin e) ℤ (relativeCohomology ℤ ↥(C ∪ range j) ℤ (Subtype.val ⁻¹' C) 1))
      (z : Basis (Fin (a + b)) ℤ (relativeCohomology ℤ Z ℤ C 0))
      (z' : Basis (Fin (d + e)) ℤ (relativeCohomology ℤ Z ℤ C 1)),
      (∀ i, relativeCohomology.map ℤ ℤ 0 (.id Z) (fun _ hz => .inl hz) (x i) = z (i.castAdd b)) ∧
      (∀ i : Fin b, relativeCohomology.map ℤ ℤ 0 ((ContinuousMap.id Z).restrict (C ∪ range j))
        (mapsTo_preimage _ _) (z (i.natAdd a)) = y (i.natAdd c)) ∧
      (∀ i : Fin c, relativeCohomology.connecting ℤ ℤ _ _ 0 (y (i.castAdd b)) =
        x' (i.castAdd d)) ∧
      (∀ i : Fin d, relativeCohomology.map ℤ ℤ 1 (.id Z) (fun _ hz => .inl hz) (x' (i.natAdd c)) =
        z' (i.castAdd e)) ∧
      ∀ i, relativeCohomology.map ℤ ℤ 1 ((ContinuousMap.id Z).restrict (C ∪ range j))
        (mapsTo_preimage _ _) (z' (i.natAdd d)) = y' i := by
  have := finite_relativeCohomology_zero aP
  have := finite_relativeCohomology_one aP
  have := finite_relativeCohomology_zero aP'
  have := finite_relativeCohomology_one aP'
  have := finite_relativeCohomology_zero aQ
  have hid : MapsTo (ContinuousMap.id Z) C (C ∪ range j) := fun _ hz => .inl hz
  have hι : MapsTo ((ContinuousMap.id Z).restrict (C ∪ range j)) (Subtype.val ⁻¹' C) C :=
    mapsTo_preimage _ _
  have hinj : Injective (relativeCohomology.map ℤ ℤ 0 (.id Z) hid) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => (relH0Equiv _).map_eq_zero_iff.1 ?_
    refine Subtype.ext ((injective_iff_map_eq_zero _).1 h.injective₀ _ ?_)
    refine (relH0Equiv_map (h := hid) v).symm.trans ?_
    rw [hv, map_zero]
    rfl
  have hsurj : Surjective (relativeCohomology.map ℤ ℤ 1 _ hι) := fun v => by
    obtain ⟨n, hn⟩ := Submodule.mkQ_surjective _ (relH1Equiv _ v)
    obtain ⟨e, rfl⟩ := h.surjective₁ n
    refine ⟨(relH1Equiv C).symm (Submodule.Quotient.mk e), (relH1Equiv _).injective ?_⟩
    rw [← hn, ← relH1Equiv_map ((relH1Equiv C).apply_symm_apply (Submodule.Quotient.mk e)).symm]
  have hex : ∀ n, Exact (relativeCohomology.map ℤ ℤ n (.id Z) hid)
      (relativeCohomology.map ℤ ℤ n _ hι) := fun n v =>
    ⟨relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℤ ℤ n hid hι v, fun ⟨w, hw⟩ =>
      hw ▸ relativeCohomology.map_restrict_map_id ℤ ℤ n hid hι w⟩
  exact exists_bases_of_exact
    (A₁ := relativeCohomology ℤ Z ℤ (C ∪ range j) 1) (B₁ := relativeCohomology ℤ Z ℤ C 1)
    (δ := relativeCohomology.connecting ℤ ℤ _ _ 0) hinj (hex 0)
    (fun v => ⟨relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero ℤ ℤ 0 hid hι v,
      fun ⟨w, hw⟩ => hw ▸ relativeCohomology.connecting_map_restrict ℤ ℤ 0 hι w⟩)
    (fun v => ⟨relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℤ ℤ 0 hid v,
      fun ⟨w, hw⟩ => hw ▸ relativeCohomology.map_id_connecting ℤ ℤ 0 hid w⟩) (hex 1) hsurj

/-- Products of orientations of pairs are those of the orientations of the complexes. -/
theorem isProduct_toPair_iff (h : IsShortExact (tripleLeft C j) (tripleRight C j)) :
    PairOrientation.IsProduct subset_union_left P.toPair P'.toPair Q.toPair ↔
      IsProduct (tripleLeft C j) (tripleRight C j) P.toLine P'.toLine Q.toLine := by
  constructor
  · rintro ⟨a, b, c, d, e, x, x', y, y', z, z', h₁, h₂, h₃, h₄, h₅, hQ⟩
    obtain ⟨Q', hQ'⟩ := Orientation.exists_isProduct h P P'
    have := toPair_eq_of_isProduct h hQ' h₁ h₂ h₃ h₄ h₅
    rwa [Orientation.toPair_injective (PairOrientation.ext_apply z z' (hQ.trans this.symm))]
  · intro hQ
    obtain ⟨aP⟩ := P.nonempty_res
    obtain ⟨aP'⟩ := P'.nonempty_res
    obtain ⟨aQ⟩ := Q.nonempty_res
    obtain ⟨a, b, c, d, e, x, x', y, y', z, z', h₁, h₂, h₃, h₄, h₅⟩ :=
      exists_bases_of_triple h aP aP' aQ
    exact ⟨a, b, c, d, e, x, x', y, y', z, z', h₁, h₂, h₃, h₄, h₅,
      toPair_eq_of_isProduct h hQ h₁ h₂ h₃ h₄ h₅⟩

end Triple

end StatementNotions.OpenModuli
