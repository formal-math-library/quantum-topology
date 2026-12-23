/-
A torus parallel to an end of the interior of a compact 3-manifold is boundary parallel.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse
import Canon.Lemmas.Links3.Proofs.Manifold3.EssentialAnnulus
import Canon.Lemmas.Manifold3.Proofs.EndTorus.Interleaved
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.TorusDecomposition.Proofs.Parallel

/-!
# Tori parallel to an end of the interior

A closed product of the torus with a half-line in the interior of a compact orientable 3-manifold
contains a torus close to a component of the boundary.  That torus is parallel to the first level
of the product, because an inner torus of a thickened torus is parallel to each of its ends.  So the
first level is boundary parallel.

## Main results

* `Manifold3.EndTorus.isBoundaryParallel`
-/

open Function Set Topology TopManifold NormalSurfaces.TorusUniqueness
open scoped unitInterval NNReal

noncomputable section

namespace Manifold3.EndTorus

/-- A torus of the interior that is parallel to a torus of the boundary is boundary parallel. -/
theorem isBoundaryParallel_of_isParallelBy {M : Type*} [TopologicalSpace M] {T G W : Set M}
    (h : IsParallelBy T G W) (hT : Disjoint T (boundary 3 M)) (hG : G ⊆ boundary 3 M) :
    IsBoundaryParallel T := by
  obtain ⟨Φ, hΦ, -, rfl, rfl⟩ := h
  let φ := (hΦ.comp (isEmbedding_prodMkLeft (0 : I))).toHomeomorph
  refine ⟨fun p => Φ (φ.symm p.1, p.2), hΦ.comp (φ.symm.isEmbedding.prodMap .id), fun s => ?_,
    fun s => hG ⟨_, rfl⟩, fun s hs => (disjoint_left.1 hT s.2 hs).elim⟩
  exact congrArg Subtype.val (φ.apply_symm_apply s)

variable {M : Type} [TopologicalSpace M] {E : (Circle × Circle) × ℝ≥0 → ↥(boundary 3 M)ᶜ}

/-- The first part of a torus end, up to a given height. -/
def slab (E : (Circle × Circle) × ℝ≥0 → ↥(boundary 3 M)ᶜ) (r : ℝ≥0) (p : (Circle × Circle) × I) :
    M :=
  E (p.1, r * ⟨p.2, p.2.2.1⟩)

/-- The first part of a torus end is embedded. -/
theorem isEmbedding_slab (hM : IsTopologicalManifold 3 M) (hE : IsClosedEmbedding E) {r : ℝ≥0}
    (hr : 0 < r) : IsEmbedding (slab E r) := by
  have := hM.t2Space
  refine (Continuous.isClosedEmbedding (continuous_subtype_val.comp (hE.continuous.comp
    (continuous_fst.prodMk (continuous_const.mul
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))))
    fun p q hpq => ?_).isEmbedding
  have h := Prod.ext_iff.1 (hE.injective (Subtype.ext hpq))
  exact Prod.ext h.1 (Subtype.ext (congrArg NNReal.toReal (mul_left_cancel₀ hr.ne' h.2)))

/-- **A torus parallel to an end of the interior is boundary parallel.** -/
theorem isBoundaryParallel [CompactSpace M] (hM : IsTopologicalManifold 3 M) (o : Orientation 3 M)
    (hE : IsClosedEmbedding E) : IsBoundaryParallel (range fun q => (E (q, 0) : M)) := by
  have := hM.t2Space
  have hMo := Export.isOrientableManifold_of_orientation (by norm_num) hM o
  obtain ⟨c, hc, hcb, hco, hcK, hcd⟩ := exists_collar hM
  obtain ⟨x, t₁, s₁, t₂, h₁, h₂, h₃⟩ := exists_interleaved hM hE hc hcb hco hcK
  have he := isEmbedding_line hE
  -- the component of the boundary is a torus
  have key : ∀ y : Canon.manifoldBoundary 3 M,
      Canon.IsOrientableManifold 2 (connectedComponent y) ∧
        Canon.manifoldInterior 2 (connectedComponent y) = univ := fun y =>
    ⟨hMo.isOrientableManifold_boundaryComponent y,
      (hMo.isClosedTopologicalManifold_boundaryComponent y).interior_eq_univ⟩
  rw [← hM.boundary_eq_other] at key
  have hBc : IsClosed (boundary 3 M) :=
    isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart
  have : CompactSpace (boundary 3 M) := isCompact_iff_compactSpace.1 hBc.isCompact
  have : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨h⟩ := GromovThurston.nonempty_homotopyEquiv_of_interleaved he
    (hc.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap .id)) h₁ h₂ h₃
  obtain ⟨ψ⟩ := GromovThurston.nonempty_homeomorph_torus (key x).1 (key x).2 h.symm
  let k : (Circle × Circle) × ℝ → M := fun q => c ((ψ.symm q.1).1, q.2)
  have hk : IsEmbedding k := hc.isEmbedding.comp
    ((IsEmbedding.subtypeVal.comp ψ.symm.isEmbedding).prodMap .id)
  have h₁' : line E '' {q | t₁ < q.2} ⊆ range k := h₁.trans (by
    rintro _ ⟨q, rfl⟩
    exact ⟨(ψ q.1, q.2), by simp [k]⟩)
  have h₂' : ∀ q, s₁ < q.2 → k q ∈ line E '' {q | t₁ < q.2} := fun q hq =>
    h₂ ⟨(ψ.symm q.1, q.2), hq, rfl⟩
  -- a thickened torus that contains a collar of a level close to the boundary
  have hK : IsCompact (k '' (univ ×ˢ Icc (s₁ + 1) (s₁ + 3))) :=
    (isCompact_univ.prod isCompact_Icc).image hk.continuous
  obtain ⟨r, hr0, hr⟩ := exists_forall_notMem hE hK
    (disjoint_left.2 fun y hy => by obtain ⟨q, -, rfl⟩ := hy; exact hcb _)
  have hj := isEmbedding_slab hM hE hr0
  let θ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hθ0 : (θ 0 : ℝ) = 0 := by simp [θ, orderIsoIooNegOneOne, Set.codRestrict]
  let F : (Circle × Circle) × ℝ → M := fun q => k (q.1, s₁ + 2 + θ q.2)
  have hFc : Continuous F := hk.continuous.comp (by fun_prop)
  have hF : ∀ q, F q ∈ range (slab E r) := fun q => by
    obtain ⟨hθ1, hθ2⟩ := (θ q.2).2
    obtain ⟨p, -, hp⟩ := h₂' (q.1, s₁ + 2 + θ q.2) (by simp only; linarith)
    have hlt : (⟨Real.exp p.2, (Real.exp_pos _).le⟩ : ℝ≥0) < r := by
      by_contra hle
      exact hr (p.1, _) (not_lt.1 hle) ⟨_, ⟨mem_univ _, by constructor <;> simp only <;> linarith⟩,
        hp.symm⟩
    have hlt' : Real.exp p.2 < r := hlt
    have hr' : (0 : ℝ) < r := hr0
    refine ⟨(p.1, ⟨Real.exp p.2 / r, by positivity, (div_le_one hr').2 hlt'.le⟩), Eq.trans ?_ hp⟩
    refine congrArg (fun u => (E (p.1, u) : M)) (Subtype.ext ?_)
    show (r : ℝ) * (Real.exp p.2 / r) = _
    field_simp
  let f : (Circle × Circle) × ℝ → (Circle × Circle) × I := fun q => hj.toHomeomorph.symm ⟨F q, hF q⟩
  have hf : ∀ q, slab E r (f q) = F q := fun q =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨F q, hF q⟩)
  have hfc : Continuous f := hj.toHomeomorph.symm.continuous.comp (hFc.subtype_mk _)
  have hfi : Injective f := fun q q' h => by
    have h' := Prod.ext_iff.1 (hk.injective ((hf q).symm.trans ((congrArg _ h).trans (hf q'))))
    exact Prod.ext h'.1 (θ.injective (Subtype.ext (add_left_cancel h'.2)))
  obtain ⟨-, -, hTI⟩ := manifold_thickenedTorus
  have hfo := fun W (hW : IsOpen W) =>
    NormalSurfaces.TorusFamily.isOpen_image_and_subset_interior_torusLine hTI.1 hW hfc.continuousOn
      hfi.injOn
  have hf0 : ∀ q, slab E r (f (q, 0)) = k (q, s₁ + 2) := fun q => (hf _).trans (by simp [F, hθ0])
  have hs : s₁ < s₁ + 2 := by linarith
  have hin : IsInnerTorus (range fun q => f (q, 0)) := by
    refine ⟨⟨f, .of_continuous_injective_isOpenMap hfc hfi fun W hW => (hfo W hW).1, ?_, rfl⟩,
      (Published3.Links.EssentialAnnulus.isPi1Injective_range_iff
        (f := ⟨fun q => f (q, 0), by fun_prop⟩) ?_).2 fun a => ?_⟩
    · rw [← image_univ]
      exact (hfo univ isOpen_univ).2
    · exact (Continuous.isClosedEmbedding (by fun_prop)
        fun q q' h => (Prod.ext_iff.1 (hfi h)).1).isEmbedding
    · let g : C(Circle × Circle, Circle × Circle) :=
        ⟨fun q => (hk.toHomeomorph.symm ⟨line E (q, t₁ + 1), h₁' ⟨_, lt_add_one t₁, rfl⟩⟩).1,
          continuous_fst.comp (hk.toHomeomorph.symm.continuous.comp
            ((he.continuous.comp (by fun_prop)).subtype_mk _))⟩
      refine FundamentalGroup.map_injective_of_homotopic_id
        (g := g.comp ⟨Prod.fst, continuous_fst⟩) ?_ a
      refine GromovThurston.homotopic_id_of_push (t := s₁ + 2) hk he (lt_add_one t₁) h₁'
        (fun q => h₂' (q, s₁ + 2) hs) (f := ⟨fun q => (f (q, 0)).1, by fun_prop⟩) (g := g)
        (fun q => ?_) fun q => ⟨(hk.toHomeomorph.symm _).2,
          congrArg Subtype.val (hk.toHomeomorph.apply_symm_apply _)⟩
      obtain ⟨p, -, hp⟩ := h₂' (q, s₁ + 2) hs
      refine ⟨p.2, Eq.trans ?_ hp⟩
      have := Prod.ext_iff.1 (hE.injective (Subtype.ext (hp.trans (hf0 q).symm)))
      exact congrArg (fun u => line E (u, p.2)) this.1.symm
  obtain ⟨W, hW⟩ := exists_isParallelBy_end hin (Or.inl rfl)
  -- the product between the torus and the level, and the one between the level and the boundary
  obtain ⟨d, hd, hd0, hd1, hdt⟩ := hcd (s₁ + 2)
  have hT : slab E r '' (range fun q : Circle × Circle => (q, (0 : I))) =
      range fun q => (E (q, 0) : M) := by
    rw [← range_comp]
    refine congrArg range (funext fun q => congrArg (fun u => (E (q, u) : M)) ?_)
    exact mul_zero r
  have hL : slab E r '' (range fun q => f (q, 0)) = range fun q => k (q, s₁ + 2) := by
    rw [← range_comp]
    exact congrArg range (funext hf0)
  have hTL := (hW.image hj).symm
  rw [hT, hL] at hTL
  let D : (Circle × Circle) × I → M := fun p => d ((ψ.symm p.1).1, p.2)
  have hLB : IsParallelBy (range fun q => k (q, s₁ + 2)) (range fun q => ((ψ.symm q).1 : M))
      (range D) :=
    ⟨D, hd.comp ((IsEmbedding.subtypeVal.comp ψ.symm.isEmbedding).prodMap .id), rfl,
      congrArg range (funext fun q => hd0 _), congrArg range (funext fun q => hd1 _)⟩
  refine isBoundaryParallel_of_isParallelBy (hTL.trans hLB ?_)
    (disjoint_left.2 fun y hy => by obtain ⟨q, rfl⟩ := hy; exact (E _).2)
    (fun y hy => by obtain ⟨q, rfl⟩ := hy; exact (ψ.symm q).1.2)
  -- the second product lies off the first one, since its far end is in the boundary
  have hoff : D '' {p | p.2 ≠ 0} ⊆ (slab E r '' W)ᶜ := by
    obtain ⟨Φ, hΦ, hΦW, hΦ0, hΦ1⟩ := hTL
    have hDc : Continuous D := hd.continuous.comp (by fun_prop)
    have hpre : IsPreconnected (D '' {p | p.2 ≠ 0}) := by
      have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
      have h := ((isPreconnected_univ (α := Circle × Circle)).prod
        (isPreconnected_Ioc (a := (0 : ℝ)) (b := 1))).image
          (fun p : (Circle × Circle) × ℝ => D (p.1, projIcc 0 1 zero_le_one p.2))
          (hDc.comp (by fun_prop)).continuousOn
      convert h using 1
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨(p.1, p.2), ⟨mem_univ _, p.2.2.1.lt_of_ne fun h => hp (Subtype.ext h.symm),
          p.2.2.2⟩, by simp⟩
      · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
        refine ⟨_, fun h => hp.1.ne' ?_, rfl⟩
        have := congrArg Subtype.val h
        rwa [projIcc_of_mem _ ⟨hp.1.le, hp.2⟩] at this
    refine hpre.subset_left_of_subset_union
      (hΦW ▸ (isCompact_range hΦ.continuous).isClosed.isOpen_compl)
      (NormalSurfaces.TorusFamily.isOpen_product_off_ends hΦ hM.toOther).1
      (disjoint_left.2 fun y hy hy' => hy (hΦW ▸ image_subset_range _ _ hy')) ?_
      ⟨_, ⟨((1, 1), 1), one_ne_zero, rfl⟩, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine (em' (D p ∈ slab E r '' W)).imp id fun hpW => ?_
      obtain ⟨q, hq⟩ := hΦW ▸ hpW
      have hDk : D p ∈ boundary 3 M ∨ ∃ t, s₁ + 2 < t ∧ D p = k (p.1, t) := by
        by_cases h1 : p.2 = 1
        · exact Or.inl (by
            show d ((ψ.symm p.1).1, p.2) ∈ _
            rw [h1, hd1]
            exact (ψ.symm p.1).1.2)
        · exact Or.inr (hdt ((ψ.symm p.1).1, p.2) hp h1)
      refine ⟨q, ⟨fun h0 => ?_, fun h1 => ?_⟩, hq⟩
      · obtain ⟨a, ha⟩ := hΦ0.subset ⟨q.1, rfl⟩
        replace ha : (E (a, 0) : M) = D p :=
          ha.trans ((congrArg Φ (Prod.ext rfl h0.symm : (q.1, (0 : I)) = q)).trans hq)
        rcases hDk with hb | ⟨t, ht, hDt⟩
        · exact (E (a, 0)).2 (ha ▸ hb)
        · obtain ⟨u, -, hu⟩ := h₂' (p.1, t) (hs.trans ht)
          have := Prod.ext_iff.1 (hE.injective (Subtype.ext (hu.trans (hDt.symm.trans ha.symm))))
          exact (Real.exp_pos u.2).ne' (congrArg NNReal.toReal this.2)
      · obtain ⟨a, ha⟩ := hΦ1.subset ⟨q.1, rfl⟩
        replace ha : k (a, s₁ + 2) = D p :=
          ha.trans ((congrArg Φ (Prod.ext rfl h1.symm : (q.1, (1 : I)) = q)).trans hq)
        rcases hDk with hb | ⟨t, ht, hDt⟩
        · exact hcb _ (ha ▸ hb)
        · exact ht.ne (Prod.ext_iff.1 (hk.injective (ha.trans hDt))).2
    · rintro ⟨q, -, hq⟩
      have h : slab E r q = (ψ.symm (1, 1)).1 := hq.trans (hd1 _)
      exact (E _).2 (h ▸ (ψ.symm (1, 1)).1.2 : slab E r q ∈ boundary 3 M)
  rintro _ ⟨hy, p, rfl⟩
  by_cases h0 : p.2 = 0
  · exact ⟨p.1, ((congrArg (fun u => d ((ψ.symm p.1).1, u)) h0).trans (hd0 _)).symm⟩
  · exact (hoff ⟨p, h0, rfl⟩ hy).elim

end Manifold3.EndTorus
