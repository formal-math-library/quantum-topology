/-
The index of a map at a single non-degenerate zero.
-/
import Canon.Lemmas.SingularHomology.MapZeroIndex

/-!
# The index at a non-degenerate zero

If `q` is the only zero of `g` in `W` and the derivative of `g` there is invertible, the index of
`g` is the sign of the determinant of this derivative in a positive basis of the tangent space.

## Main results

* `AlgebraicTopology.zeroIndexOn_eq_sign`.
-/

open Module Set Filter
open scoped Manifold Topology

noncomputable section

namespace AlgebraicTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  (hE : finrank ℝ E = 3) (o : Manifold.Orientation I M)

/-- **Sign of the Jacobian.**  The index of a single zero `q` with invertible derivative `L`, read
in the preferred chart, is the sign of the determinant of `L` on a positive frame `P`. -/
theorem zeroIndexOn_eq_sign {W : Set M} {g : M → Fin 3 → ℝ} (hW : IsOpen W)
    (hg : ContinuousOn g W) {q : M} (hqi : I.IsInteriorPoint q) (hz : W ∩ g ⁻¹' {0} = {q})
    {L : E →L[ℝ] Fin 3 → ℝ}
    (hL : HasFDerivAt (g ∘ (extChartAt I q).symm) L (extChartAt I q q))
    (P : (Fin 3 → ℝ) ≃L[ℝ] E)
    (hP : (((Pi.basisFun ℝ (Fin 3)).reindex (finCongr hE.symm)).map P.toLinearEquiv :
      Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I q)).orientation = o.toFun q)
    (hdet : (L.comp (P : (Fin 3 → ℝ) →L[ℝ] E)).det ≠ 0) :
    zeroIndexOn hE o W g = (SignType.sign (L.comp (P : (Fin 3 → ℝ) →L[ℝ] E)).det : ℤ) := by
  have hq : q ∈ W ∧ g q = 0 := (hz.symm ▸ rfl : q ∈ W ∩ g ⁻¹' {0})
  have h : HasCompactZeros I W g :=
    ⟨hW, hg, hz.symm ▸ isCompact_singleton, by rw [hz]; rintro x rfl; exact hqi⟩
  set φ := extChartAt I q with hφ
  -- the parametrisation along the frame
  let G : (Fin 3 → ℝ) → M := fun y => φ.symm (φ q + P y)
  have hG0 : G 0 = q := by simp [G, hφ]
  let T : Set E := interior φ.target
  have hT : φ q ∈ T := ModelWithCorners.isInteriorPoint_iff.1 hqi
  have hTop : IsOpen ((fun y => φ q + P y) ⁻¹' T) :=
    isOpen_interior.preimage (continuous_const.add P.continuous)
  have hGc : ContinuousOn G ((fun y => φ q + P y) ⁻¹' T) :=
    ((continuousOn_extChartAt_symm q).mono interior_subset).comp
      (continuous_const.add P.continuous).continuousOn fun y hy => hy
  let D : Set (Fin 3 → ℝ) := (fun y => φ q + P y) ⁻¹' T ∩ G ⁻¹' W
  have hD : IsOpen D := hGc.isOpen_inter_preimage hTop hW
  have h0D : (0 : Fin 3 → ℝ) ∈ D := ⟨by simpa using hT, by show G 0 ∈ W; rw [hG0]; exact hq.1⟩
  have hGD : ContinuousOn G D := hGc.mono inter_subset_left
  have hGinj : InjOn G D := fun y hy y' hy' he => by
    have := φ.symm.injOn (interior_subset hy.1) (interior_subset hy'.1) he
    exact P.injective (add_left_cancel this)
  let F : (Fin 3 → ℝ) → Fin 3 → ℝ := g ∘ G
  have hFc : ContinuousOn F D := hg.comp hGD fun y hy => hy.2
  have hF0 : ∀ y ∈ D, F y = 0 → y = 0 := fun y hy h0 => by
    have : G y ∈ W ∩ g ⁻¹' {0} := ⟨hy.2, h0⟩
    rw [hz] at this
    exact hGinj hy h0D (this.trans hG0.symm)
  have hline : HasFDerivAt (fun y => φ q + P y) (P : (Fin 3 → ℝ) →L[ℝ] E) (0 : Fin 3 → ℝ) :=
    (P : (Fin 3 → ℝ) →L[ℝ] E).hasFDerivAt.const_add _
  have hFd : HasFDerivAt F (L.comp (P : (Fin 3 → ℝ) →L[ℝ] E)) 0 :=
    HasFDerivAt.comp (g := g ∘ φ.symm) (0 : Fin 3 → ℝ) (by simpa using hL) hline
  obtain ⟨a, ha, -, -, t₀, ht₀, ht, b, hor, hb⟩ := exists_small_simplex hD h0D
  have hface : ∀ t : stdSimplex ℝ (Fin 4), (∃ k, t k = 0) → SingularSimplex.affine a t ≠ 0 := by
    rintro t ⟨k, hk⟩ he
    exact (Manifold.eq_of_affine_eq_of_linearIndependent (a := a) (by
      rw [show (fun i : Fin 3 => a i.succ - a 0) = b ∘ finCongr (Module.finrank_fin_fun ℝ).symm from
        funext fun i => (hb _ i.succ (by simp)).symm]
      exact b.linearIndependent.comp _ (Equiv.injective _))
      (he.trans ht.symm) k).trans_ne (ht₀ k).ne' hk
  have hbd : singularChainBoundary (Fin 3 → ℝ) 3
      (Finsupp.single (affineSimplexOn hFc a ha) (1 : ℤ)) ∈
        singularChainsIn (Fin 3 → ℝ) {0}ᶜ (3 - 1) :=
    singularChainBoundary_single_affineSimplexOn_mem hFc a ha 1 fun t hk he =>
      hface t hk (hF0 _ (ha t) he)
  -- the simplex of the manifold
  let σ : singularChain M 3 := Finsupp.single (affineSimplexOn hGD a ha) (1 : ℤ)
  have hσb : singularChainBoundary M 3 σ ∈ singularChainsIn M (zeroChart h).zeroSetᶜ (3 - 1) := by
    rw [zeroSet_zeroChart, hz]
    exact singularChainBoundary_single_affineSimplexOn_mem hGD a ha 1 fun t hk he =>
      hface t hk (hGinj (ha t) h0D (he.trans hG0.symm))
  have hσl : Manifold.IsLocalCycleAt o σ q := by
    let e : Fin (finrank ℝ E) ≃ Fin (finrank ℝ (Fin 3 → ℝ)) :=
      finCongr (hE.trans (Module.finrank_fin_fun ℝ).symm)
    let b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I q) :=
      (b.reindex e.symm).map P.toLinearEquiv
    refine Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq hE hGD (hD.mem_nhds h0D) hG0
      hqi (fun y hy he => hGinj hy h0D (he.trans hG0.symm)) P ?_ a ha t₀ ht₀ ht b' ?_ 1
      (Or.inl ⟨?_, rfl⟩)
    · refine hline.congr_of_eventuallyEq ?_
      filter_upwards [hD.mem_nhds h0D] with y hy
      exact φ.right_inv (interior_subset hy.1)
    · intro i k hk
      refine (Module.Basis.map_apply _ _ _).trans (congrArg P ?_)
      rw [Module.Basis.reindex_apply]
      exact hb _ k (by simpa [e] using hk)
    · rw [← hP]
      show ((b.reindex e.symm).map P.toLinearEquiv).orientation =
        (((Pi.basisFun ℝ (Fin 3)).reindex (finCongr hE.symm)).map P.toLinearEquiv).orientation
      rw [Module.Basis.orientation_map, Module.Basis.orientation_map]
      refine congrArg _ ?_
      suffices key : ∀ (n : ℕ) (hn : n = finrank ℝ (Fin 3 → ℝ)) (hn' : n = 3),
          (b.reindex (finCongr hn).symm).orientation =
            ((Pi.basisFun ℝ (Fin 3)).reindex (finCongr hn'.symm)).orientation from
        key _ (hE.trans (Module.finrank_fin_fun ℝ).symm) hE
      rintro n rfl hn'
      rw [show b.reindex (finCongr rfl).symm = b from
        Module.Basis.eq_of_apply_eq fun i => by simp, hor]
      rfl
  rw [zeroIndexOn_eq hE o h, (zeroChart h).orientedIndex_eq_chainIndex hE o
    (hasCompactZeroSet_zeroChart h) hσb (by rw [zeroSet_zeroChart, hz]; rintro x rfl; exact hσl)]
  -- it comes from the open set
  let P₀ : C(stdSimplex ℝ (Fin 4), W) :=
    ⟨fun t => ⟨G (SingularSimplex.affine a t), (ha t).2⟩,
      (hGD.comp_continuous (SingularSimplex.affine a).continuous ha).subtype_mk _⟩
  let c₀ : singularChain (zeroChart h).nhd 3 := Finsupp.single (SingularSimplex.ofMap P₀) (1 : ℤ)
  have hpush : singularChainPush 3 (zeroChart h).incl c₀ = σ :=
    (singularChainPush_single _ _ _ _).trans rfl
  have hc₀ : singularChainBoundary (zeroChart h).nhd 3 c₀ ∈
      singularChainsIn (zeroChart h).nhd (zeroChart h).puncturedNhd (3 - 1) := by
    refine mem_singularChainsIn_of_singularChainPush_mem (f := (zeroChart h).incl)
      Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, hpush]
    refine (mem_singularChainsIn_iff _).2 fun τ hτ t => ?_
    have h2 : singularChainBoundary M 3 σ ∈ singularChainsIn M W (3 - 1) :=
      singularChainBoundary_mem_singularChainsIn (n := 3) (single_mem_singularChainsIn_of_forall_mem
        _ (fun t => by rw [affineSimplexOn, SingularSimplex.toMap_ofMap]; exact (ha t).2) 1)
    have hW' := (mem_singularChainsIn_iff _).1 h2 τ hτ t
    exact ⟨⟨_, hW'⟩, (mem_singularChainsIn_iff _).1 hσb τ hτ t, rfl⟩
  rw [← hpush, (zeroChart h).chainIndex_incl hc₀,
    show singularChainPush 3 (zeroChart h).toMap c₀ =
      Finsupp.single (affineSimplexOn hFc a ha) (1 : ℤ) from
        (singularChainPush_single _ _ _ _).trans rfl]
  exact localDegree_affineSimplexOn hFc (hD.mem_nhds h0D) (by show g (G 0) = 0; rw [hG0]; exact hq.2)
    hF0 hFd hdet a ha t₀ ht₀ ht b hor hb hbd

end AlgebraicTopology
