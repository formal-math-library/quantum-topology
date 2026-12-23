/-
Solutions of the matching equations with compatible middle types are surfaces.
-/
import Canon.Lemmas.NormalSurface.Gluing.Isotopy
import Canon.Lemmas.NormalSurface.Skeleton.Model
import Canon.Lemmas.NormalSurface.Skeleton.TargetLayout

/-!
# Realisation of coordinates

Compatible numbers of pieces with at most one octagon in each tetrahedron are realised there by
flat models.  Their points on the edges are moved to equally spaced ones, which agree on glued
edges when the matching equations hold.  On one face of each glued pair this move is extended
anyhow, and on the partner so that the arcs go onto the relabelled moved arcs of the first.  The
extensions over the tetrahedra carry the models to pieces which fit together to a surface.

## Main results

* `TetrahedralGluing.exists_hasPieceCoordinates_of_solves`: the surface.
-/

open Set NormalSurface

namespace NormalSurface

/-- A piece moved by a face-preserving homeomorphism is a piece of the same type. -/
theorem IsPieceOfType.image {k : Fin 10} {D : Set (stdSimplex ℝ (Fin 4))} (h : IsPieceOfType k D)
    {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)} (hφ : IsFacePreserving φ) :
    IsPieceOfType k (φ '' D) := by
  induction k using Fin.addCases (m := 7) (n := 3) with
  | left k =>
    rw [show Fin.castAdd 3 k = k.castLE (Nat.le_add_right 7 3) from rfl, isPieceOfType_disc] at h ⊢
    obtain ⟨ψ, c, hψ, hneg, hpos, rfl⟩ := h
    exact ⟨ψ.trans φ, c, fun y a => (hφ _ a).trans (hψ y a), hneg, hpos, by
      rw [image_image]; rfl⟩
  | right k =>
    rw [isPieceOfType_octagon] at h ⊢
    obtain ⟨ψ, hψ, rfl⟩ := h
    exact ⟨ψ.trans φ, fun y a => (hφ _ a).trans (hψ y a), by rw [image_image]; rfl⟩

end NormalSurface

namespace TetrahedralGluing

variable {τ : Type} (g : TetrahedralGluing τ)

/-- **Admissible coordinates are realised.** -/
theorem exists_hasPieceCoordinates_of_solves {x : τ × Fin 10 → ℕ}
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) (hc : IsCompatible x)
    (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) : ∃ S, g.HasPieceCoordinates S x := by
  classical
  choose D hD hd _ using fun t => exists_layered_pieces hc t (hoct t)
  let Z : τ → Set (stdSimplex ℝ (Fin 4)) := fun t => ⋃ p, D t p
  let N : τ → Fin 4 → Fin 4 → ℕ := fun t b c => if h : b ≠ c then edgeCount x ⟨(t, b, c), h⟩ else 0
  have hN : ∀ (t : τ) (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c →
      N t b c = arcSum x (t, a) b + arcSum x (t, a) c := fun t a b c hab hac hbc => by
    simp only [N, dif_pos hbc]
    exact edgeCount_eq x ⟨(t, b, c), hbc⟩ hab hac
  have hsymm : ∀ t b c, b ≠ c → N t b c = N t c b := fun t b c hbc => by
    obtain ⟨a, hab, hac⟩ := (by decide : ∀ b c : Fin 4, ∃ a, a ≠ b ∧ a ≠ c) b c
    rw [hN t a b c hab hac hbc, hN t a c b hac hab hbc.symm, add_comm]
  let W : τ → Set (stdSimplex ℝ (Fin 4)) := fun t => spacedPoints (N t)
  let e (t : τ) : Unit → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) :=
    fun _ => skeletonMap (Z t) (W t) 1
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hec : ∀ t a, ContinuousOn (skeletonMap (Z t) (W t) 1) (faceBoundary a) := fun t a =>
    (continuousOn_skeletonMap (Z t) (W t) a).comp
      (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hone, hy⟩
  have hez : ∀ t a, ∀ y ∈ faceBoundary a, ∀ i,
      (skeletonMap (Z t) (W t) 1 y : Fin 4 → ℝ) i = 0 ↔ (y : Fin 4 → ℝ) i = 0 := by
    intro t a y hy i
    obtain ⟨b, c, -, -, hbc, hye⟩ := exists_edge_of_mem_faceBoundary hy
    exact skeletonMap_eq_zero_iff _ _ hbc hone hye i
  choose L hL hLu using fun t a => exists_isArcLayout_pieces (hD t) (hd t) a
  -- the move carries the points of a layout onto the standard ones
  have hedge : ∀ t a b c, b ≠ a → c ≠ a → c ≠ b →
      skeletonMap (Z t) (W t) 1 '' (layoutUnion (fun d => arcSum x (t, a) d) (L t a) ∩
        edgeOf b c) = W t ∩ edgeOf b c := by
    intro t a b c hba hca hcb
    have h1 := (hL t a).encard_inter_edgeOf hba hca hcb
    rw [hLu, inter_assoc, inter_eq_self_of_subset_right (edgeOf_subset_faceSet hba hca)] at h1 ⊢
    refine image_skeletonMap_one _ _ hcb.symm (cornerPoint_notMem_iUnion (hD t))
      cornerPoint_notMem_spacedPoints (finite_of_encard_eq_coe h1) (h1.trans ?_)
    rw [encard_spacedPoints_inter_edgeOf (hsymm t) hcb.symm, hN t a b c hba.symm hca.symm hcb.symm]
  let P (f : τ × Fin 4) (Ψ : Unit → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) : Prop :=
    IsFaceFamily f.2 (e f.1) Ψ
  let C (f : τ × Fin 4) (Ψ Ψ' : Unit → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) : Prop :=
    Ψ' () '' (Z (g.partner f).1 ∩ faceSet (g.partner f).2) =
      permPoint (g.vertexMap f) '' (Ψ () '' (Z f.1 ∩ faceSet f.2))
  have hfam : ∀ {t : τ} {a : Fin 4} {ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)},
      IsFaceMap a ψ → EqOn ψ (skeletonMap (Z t) (W t) 1) (faceBoundary a) →
        P (t, a) fun _ => ψ := fun hψ hψe =>
    ⟨fun _ => hψ, hψ.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2, fun _ => hψe⟩
  obtain ⟨Ψ, hΨ⟩ := exists_paired g.partner g.partner_partner g.partner_ne (P := P) (C := C)
    (fun ⟨t, a⟩ => by
      have h0 : IsArcLayout a (fun _ => 0) (fun _ _ => ∅) :=
        ⟨fun b i hi => absurd hi (Nat.not_lt_zero i),
          fun b i hi => absurd hi (Nat.not_lt_zero i),
          fun b c _ _ i j _ hj => absurd hj (Nat.not_lt_zero j)⟩
      obtain ⟨ψ, hψ, hψe, -⟩ := h0.exists_isFaceMap h0 (hec t a)
        (bijOn_skeletonMap_faceBoundary _ _ hone a) (hez t a)
        fun b i hi => absurd hi (Nat.not_lt_zero i)
      exact ⟨_, hfam hψ hψe⟩)
    (fun ⟨t, a⟩ Φ hΦ => by
      let σ := g.vertexMap (t, a)
      let t' := (g.partner (t, a)).1
      let a' := (g.partner (t, a)).2
      have hψe : EqOn (Φ ()) (skeletonMap (Z t) (W t) 1) (faceBoundary a) := hΦ.eqOn ()
      have hψ : IsFaceMap a (Φ ()) := hΦ.isFaceMap ()
      obtain ⟨hT, hTu⟩ := (hL t a).image_relabel hψ
        (fun b c hba hca hcb y hy z hz hlt => by
          rw [hψe (edgeOf_subset_faceBoundary hba hca hy),
            hψe (edgeOf_subset_faceBoundary hba hca hz)]
          exact skeletonMap_lt _ _ hcb.symm hone hy hz hlt) σ
      have hσa : σ a = a' := g.vertexMap_self (t, a)
      have hn : (fun b => arcSum x (t, a) (σ.symm b)) = fun b => arcSum x (t', a') b :=
        funext fun b => (hx (t, a) (σ.symm b)).trans (by rw [σ.apply_symm_apply])
      rw [hσa, hn] at hT
      rw [hn, hLu] at hTu
      obtain ⟨χ, hχ, hχe, hχL⟩ := (hL t' a').exists_isFaceMap hT (hec t' a')
        (bijOn_skeletonMap_faceBoundary _ _ hone a') (hez t' a')
        fun b i hi => (hL t' a').image_eq_of_boundary hT (fun b' c' hb' hc' hcb' => by
          obtain ⟨b, rfl⟩ := σ.surjective b'
          obtain ⟨c, rfl⟩ := σ.surjective c'
          have hba : b ≠ a := fun e => hb' (by rw [e]; exact hσa)
          have hca : c ≠ a := fun e => hc' (by rw [e]; exact hσa)
          have hcb : c ≠ b := fun e => hcb' (by rw [e])
          rw [hedge t' a' _ _ hb' hc' hcb', hTu]
          ext y
          obtain ⟨z, rfl⟩ := (permPoint σ).surjective y
          rw [mem_inter_iff, mem_inter_iff, (permPoint σ).injective.mem_set_image,
            permPoint_mem_edgeOf_iff]
          refine and_congr_left fun hze => ?_
          rw [permPoint_mem_spacedPoints_iff σ ?_ (hsymm t) (hsymm t') hze]
          · have h1 := hedge t a b c hba hca hcb
            rw [hLu, inter_assoc,
              inter_eq_self_of_subset_right (edgeOf_subset_faceSet hba hca)] at h1
            constructor
            · intro hz
              obtain ⟨w, ⟨hw, hwe⟩, rfl⟩ := h1.superset ⟨hz, hze⟩
              exact ⟨w, ⟨hw, edgeOf_subset_faceSet hba hca hwe⟩,
                hψe (edgeOf_subset_faceBoundary hba hca hwe)⟩
            · rintro ⟨w, ⟨hw, hwf⟩, rfl⟩
              rw [hψ.mem_edgeOf_iff hwf] at hze
              exact (h1.subset ⟨w, ⟨hw, hze⟩,
                (hψe (edgeOf_subset_faceBoundary hba hca hze)).symm⟩).1
          · rw [hN t' a' _ _ hb'.symm hc'.symm hcb'.symm, hN t a b c hba.symm hca.symm hcb.symm,
              hx (t, a) b, hx (t, a) c])
          (fun b' c' hb' hc' hcb' y hy z hz => skeletonMap_lt _ _ hcb'.symm hone hy hz) hi
      refine ⟨fun _ => χ, hfam hχ hχe, ?_⟩
      show χ '' (Z t' ∩ faceSet a') = permPoint σ '' (Φ () '' (Z t ∩ faceSet a))
      rw [← hTu, ← hLu, layoutUnion, layoutUnion]
      simp only [image_iUnion]
      exact iUnion_congr fun b => iUnion_congr fun i => iUnion_congr fun hi => hχL b i hi)
    (fun f Φ Φ' h => by
      show Φ () '' (Z (g.partner (g.partner f)).1 ∩ faceSet (g.partner (g.partner f)).2) = _
      rw [g.partner_partner, g.vertexMap_partner, show Φ' () '' _ = _ from h, image_image]
      simp only [permPoint_inv, Homeomorph.symm_apply_apply, image_id'])
  choose b hbΨ hbbij hbz using fun t => exists_boundaryFamily (e := e t)
    (Φ := fun a => Ψ (t, a)) fun a => (hΨ (t, a)).1
  choose H hH _ using fun t => exists_homeomorph_extend (ι := Empty)
    (D := fun i => i.elim) (D' := fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) (g := fun y => b t ((), y))
    ((b t).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn (hbbij t ())
    fun i => i.elim
  have hface : ∀ t, IsFacePreserving (H t) := fun t y i => by
    by_cases hy : y ∈ simplexBoundary
    · rw [hH t hy]
      exact hbz t () y hy i
    · refine ⟨fun h0 => absurd ?_ hy, fun h0 => absurd ⟨i, h0⟩ hy⟩
      obtain ⟨z, hz, hzy⟩ := (hbbij t ()).surjOn (show H t y ∈ simplexBoundary from ⟨i, h0⟩)
      exact (H t).injective ((hH t hz).trans hzy) ▸ hz
  have htrace : ∀ t a, H t '' Z t ∩ faceSet a = Ψ (t, a) () '' (Z t ∩ faceSet a) := fun t a => by
    rw [(hface t).image_inter_faceSet]
    exact image_congr fun y hy => (hH t ⟨a, hy.2⟩).trans (hbΨ t a () y hy.2)
  obtain ⟨S, hS⟩ := g.exists_tetrahedronPart_eq (fun t => H t '' Z t) fun t a y hy => by
    have h1 := htrace (g.partner (t, a)).1 (g.partner (t, a)).2
    rw [(hΨ (t, a)).2, ← htrace t a, ← g.vertexMap_self (t, a)] at h1
    have h2 := Set.ext_iff.1 h1 (permPoint (g.vertexMap (t, a)) y)
    rw [mem_inter_iff, (permPoint _).injective.mem_set_image, mem_inter_iff,
      permPoint_mem_faceSet_iff] at h2
    exact ⟨fun h => (h2.1 ⟨h, hy⟩).1, fun h => (h2.2 ⟨h, hy⟩).1⟩
  refine ⟨S, fun t => ⟨fun p => H t '' D t p, fun p => (hD t p).image (hface t),
    fun p q hpq => disjoint_image_of_injective (H t).injective (hd t hpq), ?_⟩⟩
  rw [hS t, image_iUnion]

/-- **Solutions with compatible types and at most one octagon are realised.** -/
theorem exists_hasPieceCoordinates {n : ℕ} (g : TetrahedralGluing (Fin n))
    {x : Fin n × Fin 10 → ℕ} (hsol : SolvesAll g.matchingEquations x) (hc : IsCompatible x)
    (ho : octagonCount x ≤ 1) : ∃ S, g.HasPieceCoordinates S x :=
  g.exists_hasPieceCoordinates_of_solves ((g.solvesAll_matchingEquations_iff x).1 hsol) hc
    fun t => by
      refine le_trans ?_ ho
      rw [Fin.sum_univ_three]
      exact Finset.single_le_sum (f := fun s => x (s, 7) + x (s, 8) + x (s, 9))
        (fun s _ => Nat.zero_le _) (Finset.mem_univ t)

end TetrahedralGluing
