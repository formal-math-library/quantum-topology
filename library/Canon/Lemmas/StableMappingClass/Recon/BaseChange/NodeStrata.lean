/-
The loci of curves with many nodes are small.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.NodeChart
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Topology
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GermDimension

/-!
# Curves with many nodes

The number of nodes is a function on the classes of stable curves; gluing adds one to the sum over
the pieces.  In a node chart the curves with at least `k` nodes lie in the subspaces where `k` of
the independent forms vanish, so they form a closed set, and a compact set with a map with finite
fibres into it is covered by finitely many compact sets of dimension at most `2 (d - k)`, `d` being
the complex dimension of the space.

## Main definitions

* `StableMappingClass.Recon.moduliNodes`: the number of nodes of a class.

## Main results

* `moduliNodes_relabelMap`, `moduliNodes_glueSepMap`, `moduliNodes_glueNonsepMap`.
* `isClosed_le_moduliNodes`.
* `exists_hasDimLT_cover_of_le_moduliNodes`.
-/

open Set Topology Function
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {g n g' g₁ n₁ g₂ n₂ : ℕ}

/-- The number of nodes of a class of stable curves. -/
def moduliNodes (x : StableNodalCurve.Moduli g n) : ℕ :=
  (exists_mk_eq x).choose.nodes

/-- It is that of every curve of the class. -/
theorem moduliNodes_mk (C : StableNodalCurve g n) :
    moduliNodes (StableNodalCurve.Moduli.mk C) = C.nodes :=
  nodes_eq_of_mk_eq_mk (exists_mk_eq (StableNodalCurve.Moduli.mk C)).choose_spec

/-- The node pairs are finitely many. -/
private theorem finite_nodePairs (C : StableNodalCurve g n) : C.nodePairs.Finite :=
  finite_range _

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- Relabelling keeps the nodes. -/
theorem moduliNodes_relabelMap (σ : Equiv.Perm (Fin n)) (x : StableNodalCurve.Moduli g n) :
    moduliNodes (relabelMap g σ x) = moduliNodes x := by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨D, hD, hP⟩ := exists_presented_relabelMap (isPresented_self C) σ
  rw [hD, moduliNodes_mk, moduliNodes_mk, hP.nodes_eq, ncard_nodePairs]

/-- Separating gluing adds one node. -/
theorem moduliNodes_glueSepMap (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (x : StableNodalCurve.Moduli g₁ (n₁ + 1)) (y : StableNodalCurve.Moduli g₂ (n₂ + 1)) :
    moduliNodes (glueSepMap h h' (x, y)) = moduliNodes x + moduliNodes y + 1 := by
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  obtain ⟨D, hD, hP⟩ := exists_presented_glueSepMap (isPresented_self A) (isPresented_self B) h h'
  rw [hD, moduliNodes_mk, moduliNodes_mk, moduliNodes_mk, hP.nodes_eq,
    union_singleton, ncard_insert_of_notMem _ (((finite_nodePairs A).image _).union
      ((finite_nodePairs B).image _)),
    ncard_union_eq _ ((finite_nodePairs A).image _) ((finite_nodePairs B).image _),
    ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective), ncard_nodePairs,
    ncard_nodePairs]
  · rw [disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨v, -, hv⟩
    induction u using Sym2.ind
    induction v using Sym2.ind
    simp at hv
  · rintro (⟨u, -, hu⟩ | ⟨u, -, hu⟩) <;> induction u using Sym2.ind <;> simp at hu

/-- Non-separating gluing adds one node. -/
theorem moduliNodes_glueNonsepMap (h : g' + 1 = g) (x : StableNodalCurve.Moduli g' (n + 2)) :
    moduliNodes (glueNonsepMap h x : StableNodalCurve.Moduli g n) = moduliNodes x + 1 := by
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨D, hD, hP⟩ := exists_presented_glueNonsepMap (isPresented_self A) h
  rw [hD, moduliNodes_mk, moduliNodes_mk, hP.nodes_eq, union_singleton,
    ncard_insert_of_notMem _ (finite_nodePairs A), ncard_nodePairs]
  rintro ⟨k, hk⟩
  refine mark_notMem_branchSet A (Fin.last n).castSucc ?_
  rcases Sym2.eq_iff.1 hk with ⟨hk', -⟩ | ⟨-, hk'⟩
  · exact Or.inl ⟨k, hk'⟩
  · exact Or.inr ⟨k, hk'⟩

/-- The curves near a curve have no more nodes. -/
private theorem exists_chart_moduliNodes (hg : 2 < 2 * g + n) (x : StableNodalCurve.Moduli g n) :
    ∃ (c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n))
      (ℓ : Fin (moduliNodes x) → (Fin (3 * g + n - 3) → ℂ) →L[ℂ] ℂ),
      c.toFun 0 = x ∧ Surjective (fun v j => ℓ j v) ∧
        ∀ v ∈ c.source, moduliNodes (c.toFun v) = Nat.card {j // ℓ j v = 0} := by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨c, ℓ, hc0, -, -, -, hsurj, -, hnodes, -⟩ := exists_nodeChart hg C
  rw [moduliNodes_mk]
  refine ⟨c, ℓ, hc0, hsurj, fun v hv => ?_⟩
  obtain ⟨C', hC'⟩ := exists_mk_eq (c.toFun v)
  rw [← hC', moduliNodes_mk, hnodes v hv C' hC']

/-- **The curves with at least `k` nodes form a closed set.** -/
theorem isClosed_le_moduliNodes (hg : 2 < 2 * g + n) (k : ℕ) :
    IsClosed {x : StableNodalCurve.Moduli g n | k ≤ moduliNodes x} := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_)
  obtain ⟨c, ℓ, hc0, -, hnodes⟩ := exists_chart_moduliNodes hg x
  refine ⟨c.target, ?_, c.isOpen_image _ Subset.rfl c.isOpen_source, ⟨0, c.zero_mem, hc0⟩⟩
  rintro _ ⟨v, hv, rfl⟩ hk
  exact hx (hk.trans ((hnodes v hv).trans_le
    ((Finite.card_subtype_le _).trans (Nat.card_fin _).le)))

/-- The common zeros of `k` of some independent forms are an image of `ℝ ^ (2 (d - k))`. -/
private theorem exists_zeros_eq_range {d N k : ℕ} (ℓ : Fin N → (Fin d → ℂ) →L[ℂ] ℂ)
    (hℓ : Surjective fun v j => ℓ j v) (s : Finset (Fin N)) (hs : s.card = k) :
    ∃ L : (Fin (2 * (d - k)) → ℝ) →ₗ[ℝ] Fin d → ℂ, ∀ v, (∀ j ∈ s, ℓ j v = 0) → v ∈ range L := by
  let Φ : (Fin d → ℂ) →ₗ[ℂ] s → ℂ := LinearMap.pi fun j => (ℓ j).toLinearMap
  have hΦ : Surjective Φ := fun a => by
    obtain ⟨v, hv⟩ := hℓ fun j => if h : j ∈ s then a ⟨j, h⟩ else 0
    exact ⟨v, funext fun j => (congrFun hv j).trans (dif_pos j.2)⟩
  have hker : Module.finrank ℂ (LinearMap.ker Φ) = d - k := by
    have h := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.2 hΦ, finrank_top] at h
    simp at h
    omega
  have hreal : Module.finrank ℝ ((LinearMap.ker Φ).restrictScalars ℝ) = 2 * (d - k) :=
    (finrank_real_of_complex (LinearMap.ker Φ)).trans (by rw [hker])
  let e := LinearEquiv.ofFinrankEq (R := ℝ) (Fin (2 * (d - k)) → ℝ)
    ((LinearMap.ker Φ).restrictScalars ℝ) (by rw [Module.finrank_fin_fun, hreal])
  refine ⟨((LinearMap.ker Φ).restrictScalars ℝ).subtype.comp e.toLinearMap, fun v hv => ?_⟩
  exact ⟨e.symm ⟨v, funext fun j => hv j j.2⟩, by simp⟩

/-- **Smallness of the curves with at least `k` nodes.**  A compact set with a map with finite
fibres into them is covered by finitely many compact sets of dimension at most `2 (d - k)`. -/
theorem exists_hasDimLT_cover_of_le_moduliNodes (hg : 2 < 2 * g + n) (k : ℕ) {W : Type u}
    [TopologicalSpace W] [T2Space W] {K : Set W} (hK : IsCompact K)
    (φ : C(W, StableNodalCurve.Moduli g n)) (hk : ∀ w ∈ K, k ≤ moduliNodes (φ w))
    (hfin : ∀ y, (K ∩ φ ⁻¹' {y}).Finite) :
    ∃ t : Finset (Set W), (∀ F ∈ t,
      IsCompact F ∧ HasDimLT F (2 * (3 * g + n - 3 - k) + 1)) ∧ K ⊆ ⋃ F ∈ t, F := by
  classical
  choose c ℓ hc0 hsurj hnodes using exists_chart_moduliNodes (g := g) (n := n) hg
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => φ ⁻¹' (c x).target)
    (fun x => ((c x).isOpen_image _ Subset.rfl (c x).isOpen_source).preimage φ.continuous)
    fun w _ => mem_iUnion.2 ⟨φ w, 0, (c _).zero_mem, hc0 _⟩
  obtain ⟨F, hF, hFU, hcov⟩ := hK.finite_compact_cover t (fun x => φ ⁻¹' (c x).target)
    (fun x _ => ((c x).isOpen_image _ Subset.rfl (c x).isOpen_source).preimage φ.continuous) ht
  refine ⟨t.image F, fun G hG => ?_, fun w hw => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hG
    have hFK : F x ⊆ K := hcov ▸ subset_iUnion₂ (s := fun i _ => F i) x hx
    choose L hL using fun s : {s : Finset (Fin (moduliNodes x)) // s.card = k} =>
      exists_zeros_eq_range (ℓ x) (hsurj x) s.1 s.2
    refine ⟨hF x, hasDimLT_of_orbifoldChart (c x) (hF x) φ.continuous.continuousOn
      (fun y => (hfin y).subset (inter_subset_inter_left _ hFK)) L fun w hw => ?_⟩
    obtain ⟨v, hv, hvw⟩ := hFU x hw
    have hcard := (hk w (hFK hw)).trans_eq ((congrArg moduliNodes hvw.symm).trans (hnodes x v hv))
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    obtain ⟨s, hs, hsk⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨u, hu⟩ := hL ⟨s, hsk⟩ v fun j hj => (Finset.mem_filter.1 (hs hj)).2
    exact ⟨⟨s, hsk⟩, u, hu ▸ hv, hu ▸ hvw⟩
  · rw [hcov] at hw
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨F x, Finset.mem_image_of_mem _ hx, hwx⟩

end StableMappingClass.Recon
