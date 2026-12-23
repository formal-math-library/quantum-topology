/-
Sewing elements by dual bases of an invariant pairing.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Uniqueness

/-!
# Sewing elements and dual bases

The modules of a label `μ` and of its dual have an invariant pairing, one up to scale.  It pairs the
vectors of one energy perfectly, and sewing elements are the sums `∑ vᵢ ⊗ vⁱ` over dual bases of
these vectors, one for each energy: this is how Tsuchiya, Ueno and Yamada define them.

## Main results

* `FarTopology.ConformalBlocks.exists_invariant_dualBases`: the invariant pairing.
* `FarTopology.ConformalBlocks.isSewingElements_iff_exists_dualBases`: sewing elements are given by
  dual bases.
-/

noncomputable section

open scoped TensorProduct
open Module CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

section Pairing

variable {k M M' : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
  {B : M →ₗ[k] M' →ₗ[k] k} {E F : Submodule k M} {E' F' : Submodule k M'} {m p : ℕ}
  {b : Basis (Fin m) k E} {b' : Basis (Fin m) k E'} {c : Basis (Fin p) k F}
  {c' : Basis (Fin p) k F'}

/-- A vector in one of two dual bases. -/
theorem sum_apply_smul_left (h : ∀ i j, B (b i) (b' j) = if i = j then 1 else 0) {u : M}
    (hu : u ∈ E) : ∑ i, B u (b' i) • (b i : M) = u := by
  have e := congrArg E.subtype (b.sum_repr ⟨u, hu⟩)
  simp only [map_sum, map_smul, Submodule.subtype_apply] at e
  conv_rhs => rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  conv_lhs => rw [← e]
  simp [h]

/-- A vector in the other one of two dual bases. -/
theorem sum_apply_smul_right (h : ∀ i j, B (b i) (b' j) = if i = j then 1 else 0) {u : M'}
    (hu : u ∈ E') : ∑ i, B (b i) u • (b' i : M') = u := by
  refine sum_apply_smul_left (B := B.flip) (b := b') (b' := b) (fun i j => ?_) hu
  rw [LinearMap.flip_apply, h]
  exact if_congr eq_comm rfl rfl

/-- Skew adjoint maps cancel on the sums over dual bases. -/
theorem sum_tmul_add_sum_tmul (h : ∀ i j, B (b i) (b' j) = if i = j then 1 else 0)
    (h' : ∀ i j, B (c i) (c' j) = if i = j then 1 else 0) {f : M →ₗ[k] M} {f' : M' →ₗ[k] M'}
    (hf : ∀ u ∈ E, f u ∈ F) (hf' : ∀ u ∈ F', f' u ∈ E') (hB : ∀ u v, B (f u) v + B u (f' v) = 0) :
    ∑ i, f (b i) ⊗ₜ[k] (b' i : M') + ∑ j, (c j : M) ⊗ₜ[k] f' (c' j) = 0 := by
  have h1 (i) : f (b i) ⊗ₜ[k] (b' i : M') =
      ∑ j, (c j : M) ⊗ₜ[k] (B (f (b i)) (c' j) • (b' i : M')) := by
    conv_lhs => rw [← sum_apply_smul_left h' (hf _ (b i).2)]
    simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul]
  simp only [h1]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← TensorProduct.tmul_sum, ← TensorProduct.tmul_add]
  rw [← sum_apply_smul_right h (hf' _ (c' j).2)]
  simp only [← Finset.sum_add_distrib, ← add_smul, hB, zero_smul, Finset.sum_const_zero,
    TensorProduct.tmul_zero]

end Pairing

/-- Independent subspaces that contain subspaces which span are equal to these. -/
theorem eq_of_le_of_iSupIndep {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]
    {A B : ι → Submodule k M} (h : ∀ i, A i ≤ B i) (hB : iSupIndep B) (hA : ⨆ i, A i = ⊤) (i : ι) :
    A i = B i := by
  refine (h i).antisymm ?_
  have h1 : A i ⊔ ⨆ (j) (_ : j ≠ i), A j = ⊤ := by
    rw [eq_top_iff, ← hA]
    refine iSup_le fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl)
  have h2 : B i ⊓ ⨆ (j) (_ : j ≠ i), A j = ⊥ := le_bot_iff.1 <|
    (inf_le_inf_left _ (iSup₂_mono fun j _ => h j)).trans (hB i).le_bot
  calc B i = (A i ⊔ ⨆ (j) (_ : j ≠ i), A j) ⊓ B i := by rw [h1, top_inf_eq]
    _ = A i ⊔ (⨆ (j) (_ : j ≠ i), A j) ⊓ B i := sup_inf_assoc_of_le _ (h i)
    _ ≤ A i := by rw [inf_comm, h2, sup_bot_eq]

/-- Let the eigenspaces of `L` for the values `A d` span, and let `L'` be adjoint to `L` for an
injective pairing that shows every form supported on one of these eigenspaces.  Then the pairing of
the eigenspaces of `L` and `L'` for one value is perfect. -/
theorem exists_dualBases {k M M' : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M']
    [Module k M'] {L : End k M} {L' : End k M'} {T : M' →ₗ[k] Dual k M} {A : ℤ → k}
    (hA : Function.Injective A) (hE : ⨆ d, L.eigenspace (A d) = ⊤) (hT : Function.Injective T)
    (hL : ∀ v u, T (L' v) u = T v (L u)) (d : ℤ) [Module.Finite k (L.eigenspace (A d))]
    (hd : ∀ ψ : Dual k M, (∀ c, c ≠ d → ∀ u ∈ L.eigenspace (A c), ψ u = 0) → ∃ v, T v = ψ) :
    ∃ (b : Basis (Fin (finrank k (L.eigenspace (A d)))) k (L.eigenspace (A d)))
      (b' : Basis (Fin (finrank k (L.eigenspace (A d)))) k (L'.eigenspace (A d))),
      ∀ i j, T (b' j) (b i) = if i = j then 1 else 0 := by
  have hind : iSupIndep fun d => L.eigenspace (A d) := L.eigenspaces_iSupIndep.comp hA
  have hc : IsCompl (L.eigenspace (A d)) (⨆ (c) (_ : c ≠ d), L.eigenspace (A c)) :=
    ⟨hind d, codisjoint_iff.2 <| by
      rw [eq_top_iff, ← hE]
      refine iSup_le fun c => ?_
      rcases eq_or_ne c d with rfl | h
      · exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le c h le_rfl)⟩
  have hext {f g : Dual k M} (h : ∀ c, ∀ u ∈ L.eigenspace (A c), f u = g u) : f = g :=
    LinearMap.ext fun u => by
      induction (hE ▸ Submodule.mem_top : u ∈ ⨆ d, L.eigenspace (A d)) using
        Submodule.iSup_induction' with
      | mem c u hu => exact h c u hu
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
  let r : L'.eigenspace (A d) →ₗ[k] Dual k (L.eigenspace (A d)) :=
    (L.eigenspace (A d)).dualRestrict ∘ₗ T ∘ₗ (L'.eigenspace (A d)).subtype
  have hr : Function.Bijective r := by
    refine ⟨(injective_iff_map_eq_zero r).2 fun v hv => Subtype.ext (hT ?_), fun f => ?_⟩
    · refine (hext fun c u hu => ?_).trans (map_zero T).symm
      rcases eq_or_ne c d with rfl | hc
      · exact LinearMap.congr_fun hv ⟨u, hu⟩
      · have h1 := hL v u
        rw [End.mem_eigenspace_iff.1 hu, End.mem_eigenspace_iff.1 v.2, map_smul, map_smul,
          LinearMap.smul_apply, ← sub_eq_zero, ← sub_smul] at h1
        exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 fun h => hc (hA h).symm)
    · obtain ⟨v, hv⟩ := hd (LinearMap.ofIsCompl hc f 0) fun c h u hu =>
        LinearMap.ofIsCompl_apply_right hc
          ⟨u, (le_iSup₂_of_le c h le_rfl : L.eigenspace (A c) ≤ _) hu⟩
      refine ⟨⟨v, End.mem_eigenspace_iff.2 (hT (hext fun c u hu => ?_))⟩, LinearMap.ext fun u => ?_⟩
      · rw [hL, End.mem_eigenspace_iff.1 hu, map_smul, map_smul, LinearMap.smul_apply, hv]
        rcases eq_or_ne c d with rfl | h
        · rfl
        · rw [LinearMap.ofIsCompl_apply_right hc
            ⟨u, (le_iSup₂_of_le c h le_rfl : L.eigenspace (A c) ≤ _) hu⟩]
          simp
      · exact (LinearMap.congr_fun hv u).trans (LinearMap.ofIsCompl_apply_left hc u)
  let b := finBasis k (L.eigenspace (A d))
  refine ⟨b, b.dualBasis.map (LinearEquiv.ofBijective r hr).symm, fun i j => ?_⟩
  have h := LinearMap.congr_fun ((LinearEquiv.ofBijective r hr).apply_symm_apply (b.dualBasis j))
    (b i)
  rw [Basis.dualBasis_apply_self] at h
  exact h

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The mode `m` lowers the energy by `m`. -/
theorem modeMap_mem_eigenspace (w : Weight N K) {m : ℤ} (x : sl (Fin N) ℂ) {e : ℂ}
    {u : slModule hN w} (hu : u ∈ (sugawaraOperator hN w 0).eigenspace e) :
    modeMap (slRep hN w) m x u ∈ (sugawaraOperator hN w 0).eigenspace (e - m) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rw [End.mem_eigenspace_iff] at hu ⊢
  have h : sugawaraOperator hN w 0 (modeMap (slRep hN w) m x u) -
      modeMap (slRep hN w) m x (sugawaraOperator hN w 0 u) =
        (-(m : ℂ)) • modeMap (slRep hN w) (0 + m) x u :=
    LinearMap.congr_fun ((currents (slRep hN w)
      (isSmoothModule_slRep hN w)).sugawara_commutator traceForm_nondegenerate
      (finBasis ℂ (sl (Fin (n + 2)) ℂ)) (slTraceForm_isSymm (n + 2))
      (slTraceForm_lieInvariant (n + 2)) (sum_lie_lie_dualBasis_trace _) (level_add_ne_zero K n)
      0 m x) u
  rw [zero_add] at h
  rw [hu, map_smul, sub_eq_iff_eq_add] at h
  rw [h]
  module

/-- **The invariant pairing** of the modules of a label and its dual: it pairs the vectors of one
energy perfectly. -/
theorem exists_invariant_dualBases (a : LevelLabel hN K) :
    ∃ B : slModule hN a.weight →ₗ[ℂ] slModule hN (ModularFunctor.LabelSet.dual a).weight →ₗ[ℂ] ℂ,
      (∀ m x u v, B (modeMap (slRep hN a.weight) m x u) v +
        B u (modeMap (slRep hN (ModularFunctor.LabelSet.dual a).weight) (-m) x v) = 0) ∧
      ∀ d : ℤ, ∃ (p : ℕ) (b : Basis (Fin p) ℂ ((sugawaraOperator hN a.weight 0).eigenspace
          (conformalWeight a.weight + d)))
        (b' : Basis (Fin p) ℂ ((sugawaraOperator hN
          (ModularFunctor.LabelSet.dual a).weight 0).eigenspace (conformalWeight a.weight + d))),
        (d < 0 → p = 0) ∧ ∀ i j, B (b i) (b' j) = if i = j then 1 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨l, hl⟩ := (labelEquiv n K).surjective a.weight
  have hd : (ModularFunctor.LabelSet.dual a).weight = labelEquiv n K l.rev :=
    Subtype.ext <| (congrArg dualWeight (congrArg Subtype.val hl)).symm.trans
      (labelEquiv_rev_coe l).symm
  rw [hd, ← hl]
  have h := isIntegrableModule_slRep hN l
  have h' := isIntegrableModule_slRep hN l.rev
  set w := labelEquiv n K l
  set w' := labelEquiv n K l.rev
  obtain ⟨hρ, G, σ, φ, hfg, hspan, hσm, hφ, hφpos, hφupper, hφwt, hσirr⟩ :=
    exists_dual_highestWeight_sl (slRep hN w) (fun _ _ => rfl) (level_add_ne_zero K n) h.ne_zero
      h.pos h.upper (irreducible_of_isIntegrableModule (fun _ _ => rfl) h) h.nil l.1 h.weight
  obtain ⟨e, he, -⟩ := exists_linearEquiv_highestWeight_sl (slRep hN w') σ (fun _ _ => rfl)
    (level_add_ne_zero K n) (fun i => (l.1 i.rev : ℂ)) h'.ne_zero hφ h'.pos hφpos h'.upper hφupper
    h'.weight hφwt (irreducible_of_isIntegrableModule (fun _ _ => rfl) h') hσirr
  have he' : ∀ m x v u, (e (modeMap (slRep hN w') m x v) : Dual ℂ (slModule hN w)) u =
      -(e v : Dual ℂ (slModule hN w)) (modeMap (slRep hN w) (-m) x u) := fun m x v u => by
    refine Eq.trans ?_ (hσm m x (e v) u)
    exact congrArg (fun χ : G.boundedDual => (χ : Dual ℂ (slModule hN w)) u) (he _ v)
  obtain ⟨Δ, hv, -, hlev⟩ := exists_sugawara_zero_eigenvalue (finBasis ℂ (sl (Fin (n + 2)) ℂ))
    (fun _ _ => rfl) traceForm_nondegenerate h hρ
  obtain rfl : Δ = (conformalWeight w : ℂ) :=
    smul_left_injective ℂ h.ne_zero (hv.symm.trans (sugawaraOperator_zero_slHighestVector hN w))
  set L := sugawaraOperator hN w 0
  set L' := sugawaraOperator hN w' 0
  have hL (d : ℤ) : ∀ u ∈ G.level d, L u = ((conformalWeight w : ℂ) + d) • u := hlev G hspan d
  have hE (d : ℤ) : G.level d = L.eigenspace ((conformalWeight w : ℂ) + d) :=
    eq_of_le_of_iSupIndep (fun d u hu => End.mem_eigenspace_iff.2 (hL d u hu))
      (L.eigenspaces_iSupIndep.comp fun d d' hd => by simpa using hd) G.iSup_level d
  have hLL (v u) :
      (e (L' v) : Dual ℂ (slModule hN w)) u = (e v : Dual ℂ (slModule hN w)) (L u) := by
    have h1 := map_sugawara (currents (slRep hN w') (isSmoothModule_slRep hN w')) G.contragredient
      traceForm_nondegenerate (finBasis ℂ (sl (Fin (n + 2)) ℂ)) (slTraceForm_isSymm (n + 2))
      ((n + 2 : ℕ) : ℂ) e.toLinearMap
      (fun m x v => Subtype.ext (LinearMap.ext fun u => he' m x v u)) 0 v
    have h2 := G.sugawara_contragredient traceForm_nondegenerate
      (finBasis ℂ (sl (Fin (n + 2)) ℂ)) (slTraceForm_isSymm (n + 2)) ((n + 2 : ℕ) : ℂ) 0 (e v) u
    rw [neg_zero] at h2
    exact (congrArg (fun χ : G.boundedDual => (χ : Dual ℂ (slModule hN w)) u) h1).trans h2
  let T : slModule hN w' →ₗ[ℂ] Dual ℂ (slModule hN w) := G.boundedDual.subtype ∘ₗ e.toLinearMap
  refine ⟨T.flip, fun m x u v => ?_, fun d => ?_⟩
  · change T v (modeMap (slRep hN w) m x u) + T (modeMap (slRep hN w') (-m) x v) u = 0
    rw [show T (modeMap (slRep hN w') (-m) x v) u = -T v (modeMap (slRep hN w) (- -m) x u) from
      he' (-m) x v u, neg_neg, add_neg_cancel]
  have hfin : Module.Finite ℂ (L.eigenspace ((conformalWeight w : ℂ) + d)) :=
    Module.Finite.iff_fg.2 (hE d ▸ hfg d)
  obtain ⟨b, b', hb⟩ := exists_dualBases (L := L) (L' := L') (T := T)
    (A := fun d : ℤ => (conformalWeight w : ℂ) + d) (fun d d' hd => by simpa using hd)
    ((iSup_congr fun d => (hE d).symm).trans G.iSup_level)
    (Subtype.val_injective.comp e.injective) hLL d fun ψ hψ =>
      ⟨e.symm ⟨ψ, G.dualLevel_le d fun c hc u hu => hψ c hc u (hE c ▸ hu)⟩,
        congrArg Subtype.val (e.apply_symm_apply _)⟩
  refine ⟨_, b, b', fun hd => ?_, hb⟩
  rw [← hE, G.level_neg d hd]
  exact finrank_bot ℂ _

/-- The sums over dual bases of the vectors of one energy are sewing elements. -/
theorem isSewingElements_of_dualBases {a : LevelLabel hN K} {B : slModule hN a.weight →ₗ[ℂ]
      slModule hN (ModularFunctor.LabelSet.dual a).weight →ₗ[ℂ] ℂ}
    (hB : ∀ n x u v, B (modeMap (slRep hN a.weight) n x u) v +
      B u (modeMap (slRep hN (ModularFunctor.LabelSet.dual a).weight) (-n) x v) = 0) {m : ℤ → ℕ}
    {b : ∀ d : ℤ, Basis (Fin (m d)) ℂ ((sugawaraOperator hN a.weight 0).eigenspace
      (conformalWeight a.weight + d))}
    {b' : ∀ d : ℤ, Basis (Fin (m d)) ℂ ((sugawaraOperator hN
      (ModularFunctor.LabelSet.dual a).weight 0).eigenspace (conformalWeight a.weight + d))}
    (hb : ∀ d i j, B (b d i) (b' d j) = if i = j then 1 else 0) :
    IsSewingElements hN a.weight (ModularFunctor.LabelSet.dual a).weight fun d =>
      ∑ i, (b d i : slModule hN a.weight) ⊗ₜ[ℂ]
        (b' d i : slModule hN (ModularFunctor.LabelSet.dual a).weight) := by
  refine ⟨fun d hd => Finset.sum_eq_zero fun i _ => ?_, fun h0 => ?_, fun d => ?_,
    fun n d x => ?_⟩
  · obtain ⟨_, _, h⟩ := exists_invariant_dualBases a
    obtain ⟨p, c, -, hp, -⟩ := h d
    obtain rfl := hp hd
    have : Subsingleton ((sugawaraOperator hN a.weight 0).eigenspace
      (conformalWeight a.weight + d)) := c.repr.toEquiv.subsingleton
    rw [Subsingleton.elim (b d i) 0, Submodule.coe_zero, TensorProduct.zero_tmul]
  · have hv : slHighestVector hN a.weight ∈ (sugawaraOperator hN a.weight 0).eigenspace
        (conformalWeight a.weight + ((0 : ℤ) : ℂ)) := by
      rw [Int.cast_zero, add_zero, End.mem_eigenspace_iff]
      exact sugawaraOperator_zero_slHighestVector hN a.weight
    refine (isIntegrableHighestWeight_slRep hN a.weight).2.1 ?_
    rw [← sum_apply_smul_left (hb 0) hv]
    simpa using congrArg (fun z => TensorProduct.rid ℂ _
      ((B (slHighestVector hN a.weight)).lTensor (slModule hN a.weight) z)) h0
  · rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.rTensor_tmul, End.mem_eigenspace_iff.1 (b d i).2, TensorProduct.smul_tmul']
  · rw [map_sum, map_sum]
    refine sum_tmul_add_sum_tmul (hb (d + n)) (hb d) (fun u hu => ?_) (fun u hu => ?_) (hB n x)
    · have h := modeMap_mem_eigenspace a.weight (m := n) x hu
      rwa [Int.cast_add, ← add_assoc, add_sub_cancel_right] at h
    · have h := modeMap_mem_eigenspace (ModularFunctor.LabelSet.dual a).weight (m := -n) x hu
      rwa [Int.cast_neg, sub_neg_eq_add, add_assoc, ← Int.cast_add] at h

/-- **Sewing elements are given by dual bases.**  The sequences `γ` of sewing elements for the
modules of a label and its dual are those which Tsuchiya, Ueno and Yamada define: for a pairing `B`
of the two modules with `B (J n u) v + B u (J (-n) v) = 0`, the element `γ d` is `∑ vᵢ ⊗ vⁱ`, for a
basis `vᵢ` of the vectors of energy `Δ + d` in the first module and the dual basis `vⁱ` of those in
the second. -/
theorem isSewingElements_iff_exists_dualBases {a : LevelLabel hN K}
    {γ : ℤ → slModule hN a.weight ⊗[ℂ] slModule hN (ModularFunctor.LabelSet.dual a).weight} :
    IsSewingElements hN a.weight (ModularFunctor.LabelSet.dual a).weight γ ↔
      ∃ B : slModule hN a.weight →ₗ[ℂ]
          slModule hN (ModularFunctor.LabelSet.dual a).weight →ₗ[ℂ] ℂ,
        (∀ n x u v, B (modeMap (slRep hN a.weight) n x u) v +
          B u (modeMap (slRep hN (ModularFunctor.LabelSet.dual a).weight) (-n) x v) = 0) ∧
        ∀ d : ℤ, ∃ (m : ℕ) (b : Basis (Fin m) ℂ ((sugawaraOperator hN a.weight 0).eigenspace
            (conformalWeight a.weight + d)))
          (b' : Basis (Fin m) ℂ ((sugawaraOperator hN
            (ModularFunctor.LabelSet.dual a).weight 0).eigenspace (conformalWeight a.weight + d))),
          (∀ i j, B (b i) (b' j) = if i = j then 1 else 0) ∧
            γ d = ∑ i, (b i : slModule hN a.weight) ⊗ₜ[ℂ]
              (b' i : slModule hN (ModularFunctor.LabelSet.dual a).weight) := by
  refine ⟨fun hγ => ?_, fun ⟨B, hB, hb⟩ => ?_⟩
  · obtain ⟨B, hB, hb⟩ := exists_invariant_dualBases a
    choose m b b' _ hb using hb
    obtain ⟨c, hc, h⟩ := (isSewingElements_of_dualBases hB hb).exists_eq_smul hγ
    refine ⟨c⁻¹ • B, fun n x u v => ?_, fun d => ⟨m d, b d, (b' d).isUnitSMul fun _ => hc.isUnit,
      fun i j => ?_, ?_⟩⟩
    · simp only [LinearMap.smul_apply, ← smul_add, hB, smul_zero]
    · simp [Basis.isUnitSMul_apply, hb, hc]
    · rw [h, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [Basis.isUnitSMul_apply]
  · choose m b b' hb hγ using hb
    rw [show γ = _ from funext hγ]
    exact isSewingElements_of_dualBases hB hb

end FarTopology.ConformalBlocks
