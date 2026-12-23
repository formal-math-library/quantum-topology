import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.LocalPotential
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Potential
import Canon.Other.Proofs.Lemmas.Topology.PiTwo.Null

/-!
# Cycles of lifted triangles when no cut is large

When no cut is large the potential of an integral cycle of lifted triangles is constant off a
small set, and then the cycle is the boundary of the tetrahedra there: every cocycle vanishes on
it.

## Main results

* `Canon.SphereTheorem.IsCoveredPolyhedron.sum_eq_zero_of_not_isLargeCut`: the vanishing.
-/

open Set Topology Geometry
open scoped Manifold Classical

noncomputable section

namespace Canon.SphereTheorem

open TriangleSurface (IsTetrahedralOrientation)

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  {p : X → M} {K K₂ : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

namespace IsCoveredPolyhedron

variable (h : IsCoveredPolyhedron p K K₂ ρ coord)
  {P : E → E → E → E → Prop} (hP : IsTetrahedralOrientation (topFaces h.finite_K 3) P)

include h hP

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- The boundary of a lifted tetrahedron, its triangles taken with their signs, is killed by
every cocycle, in whatever order each triangle is written. -/
theorem sum_triangleSign_smul_eq_zero {A : Type*} [AddCommGroup A] {H : (Fin 3 → X) → A}
    (hH : PiTwo.IsTriangleCocycle (liftedFaces p K ρ) H) {q : Finset X}
    (hq : q ∈ tetrahedra p K ρ) {o : Finset X → Fin 3 → X}
    (ho : ∀ u : Finset X, u.card = 3 → Function.Injective (o u) ∧ Finset.univ.image (o u) = u) :
    ∑ u ∈ q.powersetCard 3, triangleSign P (coord ∘ p) q (o u) • H (o u) = 0 := by
  obtain ⟨b, hbinj, hbim⟩ := exists_injective_image_eq hq.2
  have hbq : ∀ i, b i ∈ q := fun i ↦ hbim ▸ Finset.mem_image_of_mem b (Finset.mem_univ i)
  have him : ∀ i : Fin 4, Finset.univ.image (b ∘ i.succAbove) = q.erase (b i) := fun i ↦ by
    rw [← Finset.image_image, Fin.image_succAbove_univ, Finset.compl_singleton,
      Finset.image_erase hbinj, hbim]
  have hcard : ∀ i : Fin 4, (q.erase (b i)).card = 3 := fun i ↦ by
    rw [Finset.card_erase_of_mem (hbq i), hq.2]
  rw [← Finset.sum_bij (s := Finset.univ (α := Fin 4))
    (f := fun i ↦ triangleSign P (coord ∘ p) q (o (q.erase (b i))) • H (o (q.erase (b i))))
    (fun i _ ↦ q.erase (b i))
    (fun i _ ↦ Finset.mem_powersetCard.2 ⟨Finset.erase_subset _ _, hcard i⟩)
    (fun i _ j _ hij ↦ hbinj (Finset.erase_injOn q (hbq i) (hbq j) hij))
    (fun u hu ↦ ?surj) fun _ _ ↦ rfl]
  case surj =>
    obtain ⟨huq, hu3⟩ := Finset.mem_powersetCard.1 hu
    obtain ⟨d, hd, hdu⟩ := Finset.exists_eq_insert_iff.2 ⟨huq, by rw [hu3, hq.2]⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1
      (show d ∈ Finset.univ.image b by rw [hbim, ← hdu]; exact Finset.mem_insert_self d u)
    exact ⟨i, Finset.mem_univ i, by rw [hi, ← hdu, Finset.erase_insert hd]⟩
  rw [← smul_zero (-(if P (coord (p (b 0))) (coord (p (b 1))) (coord (p (b 2))) (coord (p (b 3)))
    then (1 : ℤ) else -1)), ← hH.boundary b (hbim ▸ hq.1), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hoinj, hoim⟩ := ho _ (hcard i)
  rw [smul_smul, ← h.triangleSign_succAbove hP hq hbinj hbim, smul_eq_smul_of_image_eq
    (fun τ _ _ _ _ hij ↦ h.triangleSign_swap hP hq hij) (fun τ _ _ _ _ hij ↦ hH.swap τ _ _ hij)
    hoinj hoim (hbinj.comp Fin.succAbove_right_injective) (him i)]

/-- When no cut is large, a cycle of lifted triangles with no vertex over the outside is killed by
every cocycle: it is the boundary of finitely many lifted tetrahedra. -/
theorem sum_eq_zero_of_not_isLargeCut [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {ι : Type*} [Fintype ι] (τ : ι → Fin 3 → X)
    (hτ : ∀ t, Function.Injective (τ t) →
      Finset.univ.image (τ t) ∈ liftedFaces p K ρ ∧ ∀ i, p (τ t i) ∉ outside K ρ)
    (hcycle : ∀ f : X → X → ℤ, (∀ a b, f b a = -f a b) →
      ∑ t, (f (τ t 1) (τ t 2) + f (τ t 2) (τ t 0) + f (τ t 0) (τ t 1)) = 0)
    (hno : ¬ ∃ B, IsLargeCut p K ρ B) {A : Type*} [AddCommGroup A] {H : (Fin 3 → X) → A}
    (hH : PiTwo.IsTriangleCocycle (liftedFaces p K ρ) H) : ∑ t, H (τ t) = 0 := by
  let ε := triangleSign P (coord ∘ p)
  have card_im : ∀ {t : ι}, (Finset.univ.image (τ t)).card = 3 → Function.Injective (τ t) :=
    fun hc i j hij ↦ Finset.card_image_iff.1 (by rw [hc]; rfl)
      (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) hij
  let J : Finset X → Finset X → ℤ := fun q q' ↦
    ∑ t, if Finset.univ.image (τ t) = q ∩ q' then ε q' (τ t) else 0
  obtain ⟨n, hn, hnc⟩ := h.exists_potential (J := J)
    (fun q _ q' _ hqq' v hv hvo ↦ Finset.sum_eq_zero fun t _ ↦ if_neg fun e ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (e.symm ▸ hv)
      exact (hτ t (card_im (e.symm ▸ hqq'))).2 i (hi ▸ hvo))
    (fun v hv ↦ h.exists_local_potential hP τ (fun t ht ↦ (hτ t ht).1) hcycle hv)
  have hfin : {t : Finset X × Finset X | t.1 ∈ tetrahedra p K ρ ∧ t.2 ∈ tetrahedra p K ρ ∧
      (t.1 ∩ t.2).card = 3 ∧ n t.1 ≠ n t.2}.Finite := by
    refine (Set.Finite.biUnion (Set.toFinite {t | Function.Injective (τ t)}) fun t ht ↦
      (h.finite_setOf_superset (hτ t ht).1).prod (h.finite_setOf_superset (hτ t ht).1)).subset ?_
    rintro ⟨q, q'⟩ ⟨hq, hq', hqq', hne⟩
    have hJ : J q q' ≠ 0 := fun e ↦ hne (by linarith [hn q hq q' hq' hqq'])
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
    have him : Finset.univ.image (τ t) = q ∩ q' := by_contra fun e ↦ ht (if_neg e)
    exact mem_biUnion (card_im (him ▸ hqq')) ⟨⟨hq, him ▸ Finset.inter_subset_left⟩,
      hq', him ▸ Finset.inter_subset_right⟩
  obtain ⟨k, hNfin, hNout⟩ := h.exists_isSmall_ne hnc hfin hno
  set N := hNfin.toFinset
  have hN : ∀ {q}, q ∈ N ↔ q ∈ tetrahedra p K ρ ∧ n q ≠ k := fun {q} ↦ by simp [N]
  let U := N.biUnion (Finset.powersetCard 3) ∪
    ((Finset.univ.filter fun t ↦ Function.Injective (τ t)).image fun t ↦ Finset.univ.image (τ t))
  have hU : ∀ u ∈ U, u ∈ liftedFaces p K ρ ∧ u.card = 3 ∧ ∀ v ∈ u, p v ∉ outside K ρ := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · obtain ⟨q, hq, hqu⟩ := Finset.mem_biUnion.1 hu
      obtain ⟨huq, hu3⟩ := Finset.mem_powersetCard.1 hqu
      exact ⟨down_closed (hN.1 hq).1.1 huq (Finset.card_pos.1 (by omega)), hu3,
        fun v hv ↦ hNout q (hN.1 hq) v (huq hv)⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      have hinj := (Finset.mem_filter.1 ht).2
      refine ⟨(hτ t hinj).1, by rw [Finset.card_image_of_injective _ hinj]; rfl, fun v hv ↦ ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact (hτ t hinj).2 i
  have hord : ∀ u : Finset X, ∃ σ : Fin 3 → X, u.card = 3 →
      Function.Injective σ ∧ Finset.univ.image σ = u := fun u ↦
    if hu : u.card = 3 then (exists_injective_image_eq hu).imp fun σ hσ _ ↦ hσ
    else ⟨fun _ ↦ Classical.arbitrary X, fun e ↦ absurd e hu⟩
  choose o ho using hord
  have off : ∀ {q u : Finset X}, u ∈ U → ¬ u ⊆ q → ε q (o u) = 0 := by
    intro q u hu huq
    refine dif_neg ?_
    rintro ⟨d, -, hd⟩
    exact huq (hd ▸ (ho u (hU u hu).2.1).2.symm ▸ Finset.subset_insert d _)
  have hswap : ∑ u ∈ U, (∑ q ∈ N, (n q - k) * ε q (o u)) • H (o u) = 0 := by
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [← Finset.smul_sum, ← Finset.sum_subset (s₁ := Finset.powersetCard 3 q)
      (fun u hu ↦ Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨q, hq, hu⟩))
      fun u hu hu' ↦ by
        rw [off hu fun huq ↦ hu' (Finset.mem_powersetCard.2 ⟨huq, (hU u hu).2.1⟩), zero_smul],
      h.sum_triangleSign_smul_eq_zero hP hH (hN.1 hq).1 ho, smul_zero]
  have hu : ∀ u ∈ U, (∑ q ∈ N, (n q - k) * ε q (o u)) • H (o u) =
      ∑ t, if Finset.univ.image (τ t) = u then H (τ t) else 0 := by
    intro u huU
    obtain ⟨hul, hu3, huin⟩ := hU u huU
    obtain ⟨hoinj, hoim⟩ := ho u hu3
    obtain ⟨q₁, q₂, hne, h₁₂⟩ := h.exists_two_tetrahedra hul hu3 huin
    obtain ⟨hq₁, huq₁⟩ := h₁₂.ge (mem_insert q₁ {q₂})
    obtain ⟨hq₂, huq₂⟩ := h₁₂.ge (mem_insert_of_mem q₁ (mem_singleton q₂))
    have hinter : q₂ ∩ q₁ = u := (Finset.eq_of_subset_of_card_le
      (Finset.subset_inter huq₂ huq₁) <| by
        by_contra hgt
        have e₁ : q₂ ∩ q₁ = q₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [hq₁.2]; omega)
        have e₂ : q₂ ∩ q₁ = q₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [hq₂.2]; omega)
        exact hne (e₁.symm.trans e₂)).symm
    have hpair : ∑ q ∈ N, (n q - k) * ε q (o u) = (n q₁ - n q₂) * ε q₁ (o u) := by
      have hzero : ∀ q, q ∉ N ∩ {q₁, q₂} → q ∈ N ∨ q ∈ ({q₁, q₂} : Finset (Finset X)) →
          (n q - k) * ε q (o u) = 0 := by
        rintro q hq (hqN | hq')
        · rw [off huU fun huq ↦ hq (Finset.mem_inter.2 ⟨hqN, by
            simpa using h₁₂.le ⟨(hN.1 hqN).1, huq⟩⟩), mul_zero]
        · have hqT : q ∈ tetrahedra p K ρ := by
            rcases Finset.mem_insert.1 hq' with rfl | hq''
            · exact hq₁
            · exact Finset.mem_singleton.1 hq'' ▸ hq₂
          have : n q = k := by_contra fun e ↦ hq (Finset.mem_inter.2 ⟨hN.2 ⟨hqT, e⟩, hq'⟩)
          simp [this]
      rw [← Finset.sum_subset (s₁ := N ∩ {q₁, q₂}) Finset.inter_subset_left
          fun q hq hq' ↦ hzero q hq' (Or.inl hq),
        Finset.sum_subset Finset.inter_subset_right fun q hq hq' ↦ hzero q hq' (Or.inr hq),
        Finset.sum_pair hne]
      simp only [ε, h.triangleSign_eq_neg hP hq₁ hq₂ hne hoinj (hoim.symm ▸ hul)
        (hoim.symm ▸ huq₁) (hoim.symm ▸ huq₂)]
      ring
    rw [hpair, hn q₂ hq₂ q₁ hq₁ (hinter.symm ▸ hu3)]
    simp only [J, hinter, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with him
    · obtain ⟨d, hd, hqd⟩ := Finset.exists_eq_insert_iff.2
        ⟨(him ▸ huq₁ : Finset.univ.image (τ t) ⊆ q₁), by rw [him, hu3, hq₁.2]⟩
      rw [mul_smul, smul_eq_smul_of_image_eq
        (fun τ _ _ _ _ hij ↦ h.triangleSign_swap hP hq₁ hij)
        (fun τ _ _ _ _ hij ↦ hH.swap τ _ _ hij) (card_im (him ▸ hu3)) him hoinj hoim,
        ← mul_smul]
      simp only [ε, triangleSign_eq hd hqd.symm]
      split_ifs <;> simp
    · simp
  rw [Finset.sum_congr rfl hu, Finset.sum_comm] at hswap
  rw [← hswap]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_ite_eq]
  split_ifs with ht
  · rfl
  · exact hH.degenerate _ fun hinj ↦ ht (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ t, hinj⟩)))

end IsCoveredPolyhedron

end Canon.SphereTheorem
