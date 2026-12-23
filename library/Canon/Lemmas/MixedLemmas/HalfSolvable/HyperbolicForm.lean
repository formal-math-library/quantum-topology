/-
The classes of a half-solution span a hyperbolic form.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverManifold
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.SolutionCycles
import Canon.Lemmas.MixedLemmas.HalfSolvable.TubeClasses
import Canon.Topology.InfiniteCyclicCovering

/-!
# The hyperbolic form of a half-solution

Let `p : E → W` be an infinite cyclic covering of a compact oriented 4-manifold.  Classes of `E`
with equivariant intersection number zero have images in `W` with intersection number zero.  Classes
of a 4-manifold with intersection numbers zero and with duals are, with these duals, linearly
independent.

## Main results

* `MixedLemmas.HalfSolvable.linearIndependent_of_isIntersectionNumber`: linear independence.
* `MixedLemmas.HalfSolvable.isIntersectionNumber_push_zero`: the intersection numbers in `W`.
* `MixedLemmas.HalfSolvable.two_mul_le_rank`: the rank of the second homology.
-/

open AlgebraicTopology CassonGordon CategoryTheory CyclicCovering Set TopManifold

noncomputable section

namespace MixedLemmas.HalfSolvable

/-- **Classes with intersection numbers zero are linearly independent together with their duals.**
-/
theorem linearIndependent_of_isIntersectionNumber {X : Type} [TopologicalSpace X]
    (hX : IsTopologicalManifold (2 + 2) X) {o : Orientation (2 + 2) X} {m : ℕ} {l d : Fin m → H₂ X}
    (hll : ∀ i j, IsIntersectionNumber o (l i) (l j) 0)
    (hld : ∀ i j, IsIntersectionNumber o (l i) (d j) (if i = j then 1 else 0)) :
    LinearIndependent ℤ (Sum.elim l d) := by
  have := hX.2.1
  obtain ⟨O, hO, hOo⟩ := exists_isOrientation_manifoldInterior hX two_pos o
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  choose c hc hcl using fun i => exists_interior_chainClass_eq hX (l i)
  choose b hb hbd using fun i => exists_interior_chainClass_eq hX (d i)
  choose α hα hαd hαv using fun i =>
    (hll i i).exists_dual_cochain hX two_pos hO hOo (hc i) (hcl i)
  have hαc : ∀ i j, Finsupp.linearCombination ℤ (α i) (c j) = 0 := fun i j => by
    rw [hαv i _ (hc j) 0 (by rw [hcl]; exact hll i j), Int.cast_zero]
  have hαb : ∀ i j, Finsupp.linearCombination ℤ (α i) (b j) = if i = j then 1 else 0 :=
    fun i j => by
      rw [hαv i _ (hb j) (if i = j then 1 else 0) (by rw [hbd]; exact hld i j)]
      push_cast
      rfl
  obtain ⟨L, hL, hker⟩ : ∃ L : LinearMap.ker (singularChainBoundary ↥(manifoldInterior (2 + 2) X) 2)
      →+ H₂ ↥(manifoldInterior (2 + 2) X), (∀ x, L x = chainClass x.1) ∧
        ∀ x, L x = 0 ↔ ∃ w, singularChainBoundary _ 3 w = x.1 := by
    obtain ⟨L, -, hL, hker⟩ := FarTopology.Rank.exists_classMap
      (X := ↥(manifoldInterior (2 + 2) X)) 2
    exact ⟨L, hL, hker⟩
  let v : Fin m ⊕ Fin m → LinearMap.ker (singularChainBoundary ↥(manifoldInterior (2 + 2) X) 2) :=
    Sum.elim (fun i => ⟨c i, hc i⟩) fun i => ⟨b i, hb i⟩
  have hv : ∀ s, push₂ ⟨Subtype.val, continuous_subtype_val⟩ (L (v s)) = Sum.elim l d s := by
    rintro (i | i)
    · rw [hL]
      exact (map_chainClass _ (hc i)).trans (hcl i)
    · rw [hL]
      exact (map_chainClass _ (hb i)).trans (hbd i)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- the scalars of the module are the multiples of its group
  have hsm : ∀ (n : ℤ) (a : H₂ X), @HSMul.hSMul ℤ (H₂ X) (H₂ X)
      (@instHSMul ℤ (H₂ X) (H₂ X).isModule.toSMul) n a = n • a :=
    fun n a => int_smul_eq_zsmul (H₂ X).isModule n a
  simp only [hsm, ← hv, ← map_zsmul, ← map_sum] at hg
  obtain ⟨B, hB⟩ := (hker _).1 ((bijective_homologyMap_manifoldInterior hX 2).1
    (hg.trans (map_zero _).symm))
  have hB' : singularChainBoundary _ 3 B =
      ∑ i, g (.inl i) • c i + ∑ i, g (.inr i) • b i := by
    rw [hB]
    simp [v, Fintype.sum_sum_type]
  have hgd : ∀ i, g (.inr i) = 0 := fun j => by
    have h1 := linearCombination_singularCoboundary_eq (R := ℚ) 2 (α j) B
    rw [(mem_compactSupportCocycles.1 (hα j)).2, linearCombination_zero_cochain, hB', map_add,
      map_sum, map_sum] at h1
    simp only [map_zsmul, hαc, hαb, smul_zero, Finset.sum_const_zero, zero_add, zsmul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    exact_mod_cast h1.symm
  simp only [hgd, zero_smul, Finset.sum_const_zero, add_zero] at hB'
  have h1 := eq_zero_of_boundary_eq_sum hO hα hb hαd hαb (a := fun i => g (.inl i)) hB'
  rintro (i | i)
  · exact congrFun h1 i
  · exact hgd i

/-- A class with an intersection number has one with every class. -/
theorem _root_.MixedLemmas.IsIntersectionNumber.exists_right {X : Type} [TopologicalSpace X]
    (hX : IsTopologicalManifold (2 + 2) X) {o : Orientation (2 + 2) X} {x y : H₂ X} {n : ℤ}
    (h : IsIntersectionNumber o x y n) (y' : H₂ X) : ∃ n', IsIntersectionNumber o x y' n' := by
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  obtain ⟨x', -, K, μ, α, hx, -, hK, hμ, hμo, hcap, -⟩ := h
  obtain ⟨z, hz⟩ := (bijective_homologyMap_manifoldInterior hX 2).2 y'
  exact ⟨_, x', z, K, μ, α, hx, hz, hK, hμ, hμo, hcap, rfl⟩

/-- **Equivariant intersection number zero gives intersection number zero in the base**, for classes
with duals. -/
theorem isIntersectionNumber_push_zero {W E : Type} [TopologicalSpace W] [TopologicalSpace E]
    [CompactSpace W] (hW : IsTopologicalManifold (2 + 2) W) {p : C(E, W)} {t : E ≃ₜ E}
    {o : Orientation (2 + 2) W} {o' : Orientation (2 + 2) E} {x y z : H₂ E} {d : H₂ W} {m n : ℤ}
    (hxy : IsEquivariantIntersectionNumber o' p t x y 0)
    (hx : IsIntersectionNumber o (push₂ p x) d n) (hy : IsIntersectionNumber o' y z m) :
    IsIntersectionNumber o (push₂ p x) (push₂ p y) 0 := by
  obtain ⟨⟨hcov, hs, hpc, hfib, hfree⟩, -, hxy⟩ := hxy
  obtain ⟨x₀⟩ := (inferInstance : Nonempty E)
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  have hE : IsTopologicalManifold (2 + 2) E := isTopologicalManifold_of_isCoveringMap hW hcov
  have := hW.2.1
  have := hE.2.1
  have := pathConnectedSpace_manifoldInterior hE
  let _ := t.zpowAddAction
  obtain ⟨_, hq, hact⟩ := exists_isAddQuotientCoveringMap_restrict
    (hcov.isAddQuotientCoveringMap_zpow hs hfib fun k hk =>
      hfree k x₀ (by rw [hk, Homeomorph.one_apply]))
    (manifoldInterior_eq_preimage (n := 2 + 2) hcov.isLocalHomeomorph)
  obtain ⟨O, hO, hOo⟩ := exists_isOrientation_manifoldInterior hW two_pos o
  obtain ⟨O', hO', hOo'⟩ := exists_isOrientation_manifoldInterior hE two_pos o'
  have hpush : ∀ {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (f : C(M, N))
      {z : singularChain M 2}, singularChainBoundary M 2 z = 0 →
      singularChainBoundary N 2 (singularChainPush 2 f z) = 0 := fun f z hz => by
    rw [singularChainBoundary_singularChainPush, hz, map_zero]
  have hcyc : ∀ {M : Type} [TopologicalSpace M] {w : singularCochain M ℚ 2},
      singularCoboundary ℚ M ℚ 2 w = 0 → w ∈ cocyclesOn (univ : Set M) 2 := fun hw => by
    rw [cocyclesOn_univ]
    exact hw
  -- the classes as cycles of the interior
  obtain ⟨c, hc, hcx⟩ := exists_interior_chainClass_eq hE x
  obtain ⟨b, hb, hby⟩ := exists_interior_chainClass_eq hE y
  have hproj : ∀ {e : singularChain ↥(manifoldInterior (2 + 2) E) 2} {v : H₂ E},
      singularChainBoundary _ 2 e = 0 →
      chainClass (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ e) = v →
      chainClass (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩
        (singularChainPush 2 (proj hq) e)) = push₂ p v := fun {e v} he hv => by
    rw [← hv, push₂, map_chainClass p (hpush _ he), ← singularChainPush_comp,
      ← singularChainPush_comp]
    rfl
  obtain ⟨r, hr⟩ := hx.exists_right hW (push₂ p y)
  suffices h0 : r = 0 by rwa [h0] at hr
  -- the dual cochains
  obtain ⟨a, ha, had, hav⟩ :=
    hx.exists_dual_cochain hW two_pos hO hOo (hpush (proj hq) hc) (hproj hc hcx)
  obtain ⟨φ, hφ, hφd, hφv⟩ := (hxy 0).exists_dual_cochain hE two_pos hO' hOo' hc hcx
  obtain ⟨ψ, hψ, hψd, -⟩ := hy.exists_dual_cochain hE two_pos hO' hOo' hb hby
  obtain ⟨u, hu⟩ := exists_eq_signedOrientation (hO.pullback (p := proj hq)
    hq.isCoveringMap.isLocalHomeomorph) hO' (by norm_num) isPreconnected_univ fun x =>
      ⟨.id _, mem_univ _, LowDimensionalTopology.mapsOrientation_id _, LowDimensionalTopology.mapsOrientation_id _⟩
  have hu2 : ((u : ℤ) : ℚ) * ((u : ℤ) : ℚ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hpair : ∀ {w φ' : singularCochain ↥(manifoldInterior (2 + 2) E) ℚ 2},
      singularCoboundary ℚ _ ℚ 2 w = 0 → φ' ∈ compactSupportCocycles univ 2 →
      Oriented.cupPairing O' univ w φ' =
        (u : ℤ) * Oriented.cupPairing (pullbackOrientation (proj hq) O) univ w φ' :=
    fun hw hφ' => by
      rw [hu, cupPairing_signedOrientation hO' (by norm_num) u rfl (hcyc hw) hφ', ← mul_assoc, hu2,
        one_mul]
  -- the transfer of the dual of `x`
  obtain ⟨Φ, hΦ, hΦ1, hΦ2⟩ := exists_transfer (isAddQuotientCoveringMap_univ hq) hO isOpen_univ hφ
  have hpull : ∀ {w : singularCochain ↥(manifoldInterior (2 + 2) W) ℚ 2},
      singularCoboundary ℚ _ ℚ 2 w = 0 →
      singularCoboundary ℚ _ ℚ 2 (singularCochainMap ℚ ℚ 2 (proj hq) w) = 0 := fun hw => by
    rw [← singularCochainMap_singularCoboundary, hw, map_zero]
  have h1 : Finsupp.linearCombination ℤ a (singularChainPush 2 (proj hq) b) =
      Finsupp.linearCombination ℤ (((u : ℤ) : ℚ) • Φ) (singularChainPush 2 (proj hq) b) := by
    refine linearCombination_eq_of_cupPairing_eq hO ha (Submodule.smul_mem _ _ hΦ)
      (fun w hw => ?_) (hpush _ hb)
    have hw0 : singularCoboundary ℚ _ ℚ 2 w = 0 := by rwa [cocyclesOn_univ] at hw
    rw [← had w hw0, Oriented.cupPairing_smul_right hO isOpen_univ rfl _ hw hΦ,
      ← hΦ1 2 rfl w hw0, ← linearCombination_singularCochainMap_eq (R := ℚ), hφd _ (hpull hw0),
      hpair (hpull hw0) hφ]
    rfl
  have hΦ0 : singularCoboundary ℚ _ ℚ 2 Φ = 0 := (mem_compactSupportCocycles.1 hΦ).2
  have h2 : Finsupp.linearCombination ℤ Φ (singularChainPush 2 (proj hq) b) = 0 := by
    rw [← linearCombination_singularCochainMap_eq (R := ℚ), hψd _ (hpull hΦ0),
      hpair (hpull hΦ0) hψ]
    refine mul_eq_zero_of_right _ (((hΦ2 2 rfl ψ hψ).2).trans
      (finsum_eq_zero_of_forall_eq_zero fun k => ?_))
    have hk : singularCoboundary ℚ _ ℚ 2 (singularCochainMap ℚ ℚ 2 (deck hq k) φ) = 0 := by
      rw [← singularCochainMap_singularCoboundary, (mem_compactSupportCocycles.1 hφ).2, map_zero]
    have h3 := hφv (singularChainPush 2 (deck hq k) b) (hpush _ hb) 0 (by
      rw [← singularChainPush_comp, show (⟨Subtype.val, continuous_subtype_val⟩ : C(_, E)).comp
        (deck hq k) = ((t ^ k : E ≃ₜ E) : C(E, E)).comp ⟨Subtype.val, continuous_subtype_val⟩ from
          ContinuousMap.ext (hact k), singularChainPush_comp, ← map_chainClass _ (hpush _ hb), hby]
      exact hxy k)
    rw [← linearCombination_singularCochainMap_eq (R := ℚ), hψd _ hk, hpair hk hψ, Int.cast_zero]
      at h3
    exact (mul_eq_zero.1 h3).resolve_left fun h0 => by simp [h0] at hu2
  have h3 := hav _ (hpush (proj hq) hb) r (by rw [hproj hb hby]; exact hr)
  rw [h1, linearCombination_smul_cochain, h2, smul_zero] at h3
  exact_mod_cast h3.symm

/-- **The second homology has rank at least `2m`** when `m` classes of the covering have equivariant
intersection numbers zero and duals in the base. -/
theorem two_mul_le_rank {W E : Type} [TopologicalSpace W] [TopologicalSpace E] [CompactSpace W]
    (hW : IsTopologicalManifold (2 + 2) W) {p : C(E, W)} {t : E ≃ₜ E} {o : Orientation (2 + 2) W}
    {o' : Orientation (2 + 2) E} {m : ℕ} {l : Fin m → H₂ E} {d : Fin m → H₂ W}
    (hll : ∀ i j, IsEquivariantIntersectionNumber o' p t (l i) (l j) 0)
    (hld : ∀ i j, IsIntersectionNumber o (push₂ p (l i)) (d j) (if i = j then 1 else 0)) :
    2 * m ≤ Module.rank ℤ (H₂ W) := by
  have h := (linearIndependent_of_isIntersectionNumber hW (fun i j =>
    isIntersectionNumber_push_zero hW (hll i j) (hld i i) ((hll j j).2.2 0)) hld).cardinal_le_rank
  simpa [two_mul] using h

end MixedLemmas.HalfSolvable
