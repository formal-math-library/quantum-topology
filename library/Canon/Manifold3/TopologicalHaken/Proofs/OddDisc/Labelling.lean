/-
Labellings of triangulated spaces whose fundamental group has even involutions.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.FlowLift
import Canon.Lemmas.NormalSurfaces.EdgeGroup.Basic

/-!
# Disc labellings from the fundamental group

In a finite connected complex of tetrahedra the edge loops at a base point label the edges and
multiply inside each tetrahedron.  A function of the edges that is even on every rim is a
homomorphism of the edge group to the integers mod two, so on the edge loops it is a homomorphism
of the fundamental group up to the values on the paths that join the vertices to the base point.
So the edge loops make a disc labelling when every such homomorphism kills the involutions.

## Main results

* `NormalSurfaces.Haken.exists_isDiscLabelling`.

This file contains auxiliary lemmas only.
-/

open Canon Canon.TetraComplex AbstractSimplicialComplex
open NormalSurfaces.EdgeGroup

namespace NormalSurfaces.Haken

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  {C : TetraComplex ι}

omit [Fintype ι] in
/-- A function of the edges that is even on every rim vanishes on the relations of the edge
group. -/
theorem lift_closed_eq_one (hcov : ∀ s ∈ K.faces, ∃ t ∈ C.tets, s ⊆ t) {n : Finset ι → ZMod 2}
    (hn : ∀ F ∈ C.triangles, ∑ e ∈ F.powersetCard 2, n e = 0) (N : ι × ι → Multiplicative (ZMod 2))
    (hN : ∀ i j, (∃ s ∈ K.faces, i ∈ s ∧ j ∈ s) → i ≠ j →
      Multiplicative.toAdd (N (i, j)) = n {i, j})
    (hN₀ : ∀ i j, (i = j ∨ ¬ ∃ s ∈ K.faces, i ∈ s ∧ j ∈ s) → N (i, j) = 1) :
    ∀ r ∈ edgeRels K, FreeGroup.lift N r = 1 := by
  classical
  rintro _ (⟨i, j, rfl, hno⟩ | ⟨i, j, k, rfl, s, hs, hi, hj, hk⟩)
  · rw [FreeGroup.lift_apply_of, hN₀ i j (Or.inr hno)]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_inv, toAdd_one, ← sub_eq_add_neg]
    have hmem : ∀ {u v : ι}, u ∈ s → v ∈ s → Multiplicative.toAdd (N (u, v)) =
        if u = v then 0 else n {u, v} := fun {u v} hu hv => by
      split_ifs with h
      · rw [hN₀ u v (Or.inl h)]; rfl
      · exact hN u v ⟨s, hs, hu, hv⟩ h
    rw [hmem hi hj, hmem hj hk, hmem hi hk]
    have two : ∀ r : ZMod 2, r + r = 0 := by decide
    rcases eq_or_ne i j with rfl | hij
    · simp
    rcases eq_or_ne j k with rfl | hjk
    · simp [hij]
    rcases eq_or_ne i k with rfl | hik
    · simp [hij, hjk, Finset.pair_comm j i, two]
    simp only [if_neg hij, if_neg hjk, if_neg hik]
    obtain ⟨t, ht, hst⟩ := hcov s hs
    have hF : ({i, j, k} : Finset ι) ∈ C.triangles := C.mem_triangles.2 ⟨t, ht, by
      simp [Finset.insert_subset_iff, hst hi, hst hj, hst hk],
      Finset.card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩⟩
    have hrim : ({i, j, k} : Finset ι).powersetCard 2 = {{i, j}, {i, k}, {j, k}} := by
      ext e
      simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, he2⟩
        obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 he2
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
          Finset.mem_singleton] at he
        rcases he with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
          first | exact absurd rfl hpq | simp [Finset.pair_comm]
      · rintro (rfl | rfl | rfl) <;> simp [Finset.insert_subset_iff, hij, hik, hjk]
    have h := hn _ hF
    have hne : ∀ {u v w x y : ι}, u ∈ ({v, w} : Finset ι) → ¬ u ∈ ({x, y} : Finset ι) →
        ({v, w} : Finset ι) ≠ {x, y} := fun h h' e => h' (e ▸ h)
    rw [hrim, Finset.sum_insert, Finset.sum_pair] at h
    · have solve : ∀ p q r : ZMod 2, p + (r + q) = 0 → p + q - r = 0 := by decide
      exact solve _ _ _ h
    · exact hne (u := i) (by simp) (by simp [hij, hik])
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne (u := j) (by simp) (by simp [hij.symm, hjk]),
        hne (u := i) (by simp) (by simp [hij, hik])⟩

/-- **Edge loops make a disc labelling.** -/
theorem exists_isDiscLabelling [PathConnectedSpace K.stdRealization]
    (hC : ∀ s ∈ C.tets, s ∈ K.faces) (hcov : ∀ s ∈ K.faces, ∃ t ∈ C.tets, s ⊆ t)
    (x₀ : K.stdRealization)
    (hinv : ∀ g : FundamentalGroup K.stdRealization x₀, g * g = 1 →
      ∀ χ : FundamentalGroup K.stdRealization x₀ →* Multiplicative (ZMod 2), χ g = 1) :
    ∃ a : ι → ι → FundamentalGroup K.stdRealization x₀, IsDiscLabelling C a := by
  classical
  have hseg : ∀ {s}, s ∈ C.tets → ∀ {u v : ι}, u ∈ s → v ∈ s → ∀ t : unitInterval,
      (1 - (t : ℝ)) • (K.vertex u : ι → ℝ) + (t : ℝ) • (K.vertex v : ι → ℝ) ∈ K.stdRealization :=
    fun hs _ _ hu hv => K.lineMap_vertex_vertex_mem_realization (hC _ hs) hu hv
  refine ⟨fun u v => toFundamentalGroup K x₀ (PresentedGroup.of (u, v)),
    fun s hs u hu v hv w hw => by rw [← map_mul, of_mul_of (hC s hs) hu hv hw], hinv,
    fun n hn => ?_⟩
  let N : ι × ι → Multiplicative (ZMod 2) := fun p =>
    if (∃ s ∈ K.faces, p.1 ∈ s ∧ p.2 ∈ s) ∧ p.1 ≠ p.2 then Multiplicative.ofAdd (n {p.1, p.2})
    else 1
  have hrel := lift_closed_eq_one K hcov hn N (fun i j h h' => by simp [N, h, h'])
    fun i j h => if_neg fun h' => h.elim h'.2 fun h => h h'.1
  -- the function as a transport, and as a homomorphism of the fundamental group
  let χ₀ : Presentation K →* Multiplicative (ZMod 2) := PresentedGroup.toGroup hrel
  let τ : ∀ {x y : K.stdRealization}, Path x y → Multiplicative (ZMod 2) :=
    fun γ => χ₀ ((edgeTransport K).toFun γ)
  have τtrans : ∀ {x y z : K.stdRealization} (γ : Path x y) (δ : Path y z),
      τ (γ.trans δ) = τ γ * τ δ := fun γ δ => by
    simp only [τ, (edgeTransport K).map_trans, map_mul]
  have τsymm : ∀ {x y : K.stdRealization} (γ : Path x y), τ γ.symm = τ γ := fun γ => by
    have h : τ (γ.trans γ.symm) = 1 := by
      simp only [τ, (edgeTransport K).map_homotopic (Path.Homotopy.reflTransSymm γ |>.symm |>
        fun H => ⟨H⟩), (edgeTransport K).map_refl, map_one]
    rw [τtrans, mul_eq_one_iff_eq_inv] at h
    rw [h]
    exact (Multiplicative.toAdd.injective (CharTwo.neg_eq _)).symm
  let χ : FundamentalGroup K.stdRealization x₀ →* Multiplicative (ZMod 2) :=
    { toFun := fun g => Quotient.liftOn g (fun γ => τ γ) fun γ γ' h =>
        congrArg χ₀ ((edgeTransport K).map_homotopic h)
      map_one' := by
        show χ₀ ((edgeTransport K).toFun (Path.refl x₀)) = 1
        rw [(edgeTransport K).map_refl, map_one]
      map_mul' := fun g h => by
        induction g using Path.Homotopic.Quotient.ind
        induction h using Path.Homotopic.Quotient.ind
        rw [FundamentalGroup.mul_def, ← Path.Homotopic.Quotient.mk_trans]
        exact (τtrans _ _).trans (mul_comm _ _) }
  refine ⟨χ, fun u => Multiplicative.toAdd (τ (basePath K x₀ (K.vertex u)
    (PathConnectedSpace.joined _ _))), fun s hs u hu v hv huv => ?_⟩
  have ha : toFundamentalGroup K x₀ (PresentedGroup.of (u, v)) =
      (baseTransport K x₀).toFun (K.linePath (K.vertex u) (K.vertex v) (hseg hs hu hv)) := by
    rw [show toFundamentalGroup K x₀ (PresentedGroup.of (u, v)) = edgeLoop K x₀ (u, v) from
      PresentedGroup.toGroup.of _, edgeLoop, dif_pos (hseg hs hu hv)]
  have hl : τ (K.linePath (K.vertex u) (K.vertex v) (hseg hs hu hv)) =
      Multiplicative.ofAdd (n {u, v}) := by
    simp only [τ, edgeTransport_linePath K (hC s hs) hu hv, χ₀, PresentedGroup.toGroup.of, N]
    exact if_pos ⟨⟨s, hC s hs, hu, hv⟩, huv⟩
  rw [ha]
  simp only [baseTransport, dif_pos (PathConnectedSpace.joined x₀ (K.vertex u))]
  show n {u, v} = Multiplicative.toAdd (τ ((basePath K x₀ (K.vertex v) _).trans _)) + _ + _
  rw [τtrans, τtrans, τsymm, τsymm, hl]
  simp only [toAdd_mul, toAdd_ofAdd]
  generalize n {u, v} = r₁, Multiplicative.toAdd (τ (basePath K x₀ (K.vertex v) _)) = r₂,
    Multiplicative.toAdd (τ (basePath K x₀ (K.vertex u) _)) = r₃
  revert r₁ r₂ r₃
  decide

end NormalSurfaces.Haken
