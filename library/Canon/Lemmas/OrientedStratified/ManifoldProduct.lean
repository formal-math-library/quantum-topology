/-
The signed charts of the product of an oriented manifold with the line.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.OrientedStratified.ManifoldAtlas

/-!
# Signed charts of a product with the line

The signed charts of an oriented manifold, followed by the coordinate of the line, are signed charts
of the product with the line, which is oriented by a frame of the manifold followed by the direction
of the line.

## Main definition and result

* `MaximalAtlas.prodLine`: the product of an oriented smooth manifold with the line.
* `MaximalAtlas.isIsoAt_prodLine_ofOrientation`: local diffeomorphisms of the product to an oriented
  manifold that preserve the orientations are isomorphisms of the atlases of signed charts.
-/

open Set Filter Topology SignedModel Module OrientedStratified
open scoped ContDiff Manifold

noncomputable section

namespace Manifold.Orientation

/-- A point of `ℝ^n` and a further coordinate. -/
def snocEuclidean (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).prodCongr (.refl ℝ ℝ)).trans
    ((snocEquiv n).trans (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm)

theorem isLocalDiffeomorph_snocEuclidean (n : ℕ) :
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ (snocEuclidean n) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (snocEuclidean n).toDiffeomorph.isLocalDiffeomorph

theorem preservesAt_snocEuclidean {n : ℕ} (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    ((euclidean n).prod lineOrientation).PreservesAt (euclidean (n + 1)) (snocEuclidean n) p := by
  let c : Basis (Fin n ⊕ Fin 1) ℝ (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod (Basis.singleton (Fin 1) ℝ)
  let b : Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n) × ℝ) := c.reindex finSumFinEquiv
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) = n + 1 := by simp
  have hb : _root_.Orientation.prod (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
      (_root_.Orientation.reindex ℝ _
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation)
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation =
      (b.reindex (finCongr hn.symm)).orientation := by
    rw [← Basis.orientation_reindex]
    refine (_root_.Orientation.prod_basis_orientation _ _).trans (congrArg Basis.orientation ?_)
    refine Basis.eq_of_apply_eq fun i => ?_
    obtain ⟨k, rfl⟩ :=
      (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin n)) ℝ).surjective i
    have key : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ))) (j : Fin n ⊕ Fin 1),
        (i : ℕ) = finSumFinEquiv j → b ((finCongr hn.symm).symm i) = c j := fun i j hij =>
      (Basis.reindex_apply _ _ _).trans (congrArg _ ((Equiv.symm_apply_eq _).2 (Fin.ext hij)))
    rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_apply_apply]
    rcases k with k | k
    · refine Eq.trans ?_ (key _ (Sum.inl (Fin.cast finrank_euclideanSpace_fin k)) ?_).symm
      · simp [c]
      · simp [_root_.Orientation.finSumFinrankEquiv]
    · refine Eq.trans ?_ (key _ (Sum.inr (Fin.cast (finrank_self ℝ) k)) ?_).symm
      · simp [c]
      · have := k.2.trans_eq (finrank_self ℝ)
        simp [_root_.Orientation.finSumFinrankEquiv]
        omega
  refine preservesAt_of_basis_det_pos hn finrank_euclideanSpace_fin b
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis hb (Basis.orientation_reindex _ _).symm ?_
  have h : ∀ i, snocEuclidean n (b i) = (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis i := by
    intro i
    obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective i
    rw [Basis.reindex_apply, Equiv.symm_apply_apply]
    rcases k with k | k <;> ext i <;> refine Fin.lastCases ?_ (fun i => ?_) i <;>
      simp [c, snocEuclidean, snocEquiv_apply, Fin.ext_iff] <;> omega
  let L : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := snocEuclidean n
  have hd : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) (snocEuclidean n) p L :=
    ⟨L.continuous.continuousAt, L.hasFDerivAt.hasFDerivWithinAt⟩
  rw [hd.mfderiv]
  exact (congrArg (0 < ·) ((congrArg _ (funext h)).trans (Basis.det_self _))).mpr one_pos

end Manifold.Orientation

namespace MaximalAtlas

section ProdLine

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- The product of an oriented smooth manifold with the line. -/
def prodLine (a : MaximalAtlas (smoothGroupoid (fullSpace n)) M) :
    MaximalAtlas (smoothGroupoid (fullSpace (n + 1))) (M × (univ : Set ℝ)) :=
  a.prod univ (G' := smoothGroupoid (lastIn n univ)) fun _ => liftPartial_mem_smoothGroupoid univ

theorem prodChart_mem_prodLine {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M}
    {c : OpenPartialHomeomorph M (SignedModel (fullSpace n))} (hc : c ∈ a.charts) :
    (prodChart univ c : OpenPartialHomeomorph _ (SignedModel (fullSpace (n + 1)))) ∈
      a.prodLine.charts :=
  prodChart_mem_prod a (fun _ => liftPartial_mem_smoothGroupoid univ) hc

end ProdLine

open Manifold

theorem preservesAt_signedEuclidean_snoc {n : ℕ} (σ : ℤˣ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    ((signedEuclidean n σ).prod lineOrientation).PreservesAt (signedEuclidean (n + 1) σ)
      (Orientation.snocEuclidean n) p := by
  have h := Orientation.preservesAt_snocEuclidean p
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa [signedEuclidean] using h
  · have h1 := h.neg_neg
    rw [← Orientation.neg_prod] at h1
    simpa [signedEuclidean] using h1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {o : Orientation (𝓡 n) M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) N]
  [IsManifold (𝓡 (n + 1)) ∞ N] {o' : Orientation (𝓡 (n + 1)) N}

theorem isIsoAt_prodLine_ofOrientation {f : M × ℝ → N} {p : M × (univ : Set ℝ)}
    (hf : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ f (p.1, p.2))
    (h : (o.prod lineOrientation).PreservesAt o' f (p.1, p.2)) :
    (ofOrientation o).prodLine.IsIsoAt (ofOrientation o') (fun q => f (q.1, q.2)) p := by
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1
    (h.eventually (hf.contMDiffAt.of_le (by simp)))
  obtain ⟨Φ, hx, hΦ⟩ := hf
  obtain ⟨c, hc, hxc⟩ := exists_mem_manifoldCharts o p.1
  let i : M × ℝ ≃ₜ M × (univ : Set ℝ) :=
    (Homeomorph.refl M).prodCongr (Homeomorph.Set.univ ℝ).symm
  let ψ := Φ.toOpenPartialHomeomorph.restr U
  let C : OpenPartialHomeomorph (M × (univ : Set ℝ)) (SignedModel (fullSpace (n + 1))) :=
    prodChart univ c
  let e := (ψ.symm ≫ₕ i.toOpenPartialHomeomorph) ≫ₕ C
  have hψ : ψ.source = Φ.source ∩ U := OpenPartialHomeomorph.restr_source' _ _ hUo
  have hψf : ∀ r ∈ ψ.source, ψ.symm (f r) = r := fun r hr => by
    rw [hΦ (hψ.le hr).1]
    exact ψ.left_inv hr
  have he : e ∈ manifoldCharts o' := fun x hx => by
    have hq := ψ.map_target hx.1.1
    have hxq : f (ψ.symm x) = x := (hΦ (hψ.le hq).1).trans (ψ.right_inv hx.1.1)
    have hqc : (ψ.symm x).1 ∈ c.source := hx.2.1.1
    generalize ψ.symm x = q at hq hxq hqc
    subst hxq
    have hfq : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ f q :=
      ⟨Φ, (hψ.le hq).1, hΦ⟩
    let k : M × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
      Prod.map (fun y => WithLp.toLp 2 ((c y).2 : Fin n → ℝ)) id
    have h1 : (fun y => WithLp.toLp 2 ((e y).2 : Fin (n + 1) → ℝ)) ∘ f =ᶠ[𝓝 q]
        Orientation.snocEuclidean n ∘ k := by
      filter_upwards [ψ.open_source.mem_nhds hq] with r hr
      have : e (f r) = C (i r) := congrArg (fun r => C (i r)) (hψf r hr)
      simp only [Function.comp_apply, this]
      rfl
    have hk : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ k q :=
      (hc _ hqc).1.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.2)
    have h2 := isLocalDiffeomorphAt_of_comp_right hfq (isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hk.comp (𝓡 (n + 1)) _ (Orientation.isLocalDiffeomorph_snocEuclidean n _))
      h1.symm)
    refine ⟨h2, ?_⟩
    rw [show (e (f q)).1 = (c q.1).1 from congrArg (fun r => (C (i r)).1) (hψf q hq)]
    have h3 := (preservesAt_signedEuclidean_snoc (c q.1).1 (k q)).comp
      ((hc _ hqc).2.prodMap (Orientation.preservesAt_id _ q.2)
        ((hc _ hqc).1.mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ((Orientation.isLocalDiffeomorph_snocEuclidean n _).mdifferentiableAt (by simp))
      (hk.mdifferentiableAt (by simp))
    exact (hU q (hψ.le hq).2).of_comp_right (h3.congr_of_eventuallyEq h1.symm)
      (h2.mdifferentiableAt (by simp)) (hfq.mdifferentiableAt (by simp))
  have hC : ∀ q, q ∈ (C.restr (i.symm ⁻¹' ψ.source)).source ↔
      q.1 ∈ c.source ∧ ((q.1, (q.2 : ℝ)) : M × ℝ) ∈ ψ.source := fun q => by
    rw [OpenPartialHomeomorph.restr_source' _ _ (ψ.open_source.preimage i.symm.continuous)]
    exact and_congr_left' ⟨fun h => h.1.1, fun h => ⟨⟨h, trivial⟩, trivial⟩⟩
  refine ⟨C.restr (i.symm ⁻¹' ψ.source), restr_mem _ (prodChart_mem_prodLine
    (subset_generate _ _ hc)) (ψ.open_source.preimage i.symm.continuous), e,
    subset_generate _ _ he, (hC p).2 ⟨hxc, hψ.ge ⟨hx, hxU⟩⟩, fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2⟩ := (hC q).1 hq
    refine ⟨⟨?_, trivial⟩, ⟨?_, trivial⟩, trivial⟩
    · show f (q.1, q.2) ∈ ψ.target
      exact (hΦ (hψ.le h2).1).symm ▸ ψ.map_source h2
    · show (ψ.symm (f (q.1, q.2))).1 ∈ c.source
      rwa [hψf _ h2]
  · exact congrArg (fun r => C (i r)) (hψf _ ((hC q).1 hq).2)

end MaximalAtlas

end
