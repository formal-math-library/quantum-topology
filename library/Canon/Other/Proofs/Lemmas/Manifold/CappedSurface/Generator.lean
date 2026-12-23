import Canon.Other.Proofs.Lemmas.Manifold.FundamentalClass
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalClassDegree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ZeroSurgeryHomology
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Manifold.CappedSurface

/-!
# A capped-off surface generates the second homology of zero surgery

Zero surgery maps to the sphere by collapsing the complement of the open solid torus and
projecting to the collapsed meridian disc. On a capped-off surface the map is one to one over
the complement of the pole, so it has degree `± 1` there; as the second homology of zero surgery
is infinite cyclic, the class of the surface generates it.

## Main results

* `Canon.IsCappedOffSurface.zmultiples_eq_top`
-/

noncomputable section

open Set Topology

namespace Canon

/-- The round unit sphere of space. -/
private abbrev S2 : Type := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The disc with its boundary circle collapsed to the north pole of the round sphere: the map
is a bijection of the open disc onto the rest of the sphere, with continuous inverse. -/
theorem exists_discCollapse : ∃ (π : C(ClosedDisc, S2)) (north : S2),
    (∀ v : ClosedDisc, π v = north ↔ ‖(v : ℂ)‖ = 1) ∧
      ∃ g : C(↥({north}ᶜ : Set S2), ClosedDisc),
        (∀ u, π (g u) = u) ∧ ∀ (u : ↥({north}ᶜ : Set S2)) v, π v = (u : S2) → v = g u := by
  let s : ClosedDisc → ℝ := fun v => Real.sqrt (1 - Complex.normSq v)
  have hle : ∀ v : ClosedDisc, Complex.normSq v ≤ 1 := fun v => by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 v.2)
  let P : ClosedDisc → EuclideanSpace ℝ (Fin 3) := fun v =>
    !₂[2 * s v * (v : ℂ).re, 2 * s v * (v : ℂ).im, 2 * Complex.normSq v - 1]
  have hP : ∀ v, P v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun v => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    have hs : s v ^ 2 = 1 - Complex.normSq v := Real.sq_sqrt (by linarith [hle v])
    simp only [Real.norm_eq_abs, sq_abs]
    simp [P]
    rw [Complex.normSq_apply] at hs ⊢
    linear_combination (4 * ((v : ℂ).re * (v : ℂ).re + (v : ℂ).im * (v : ℂ).im)) * hs
  let π : C(ClosedDisc, S2) := ⟨fun v => ⟨P v, hP v⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let north : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩
  have hnorth : ∀ v : ClosedDisc, π v = north ↔ ‖(v : ℂ)‖ = 1 := fun v => by
    constructor
    · intro h
      have h2 : P v 2 = 1 := by rw [show P v = north.1 from congrArg Subtype.val h]; simp [north]
      simp [P, Complex.normSq_eq_norm_sq] at h2
      nlinarith [norm_nonneg (v : ℂ)]
    · intro h
      have hn : Complex.normSq (v : ℂ) = 1 := by rw [Complex.normSq_eq_norm_sq, h, one_pow]
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [π, P, s, hn, north]
      norm_num
  let t : S2 → ℝ := fun u => Real.sqrt ((1 - (u : EuclideanSpace ℝ (Fin 3)) 2) / 2)
  have hsq : ∀ u : S2, (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (u : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 + (u : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := fun u => by
    have := mem_sphere_zero_iff_norm.1 u.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at this
    simpa using this
  have hlt : ∀ u : ↥({north}ᶜ : Set S2), ((u : S2) : EuclideanSpace ℝ (Fin 3)) 2 < 1 := by
    rintro ⟨u, hu⟩
    refine lt_of_le_of_ne (by nlinarith [hsq u]) fun h => hu (Subtype.ext (PiLp.ext fun i => ?_))
    have h01 := hsq u
    rw [h] at h01
    have h0 : (u : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by nlinarith [h01]
    have h1 : (u : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by nlinarith [h01]
    have h' : (u : EuclideanSpace ℝ (Fin 3)) 2 = 1 := h
    fin_cases i <;> simp [north, h0, h1, h']
  have htpos : ∀ u : ↥({north}ᶜ : Set S2), 0 < t u := fun u =>
    Real.sqrt_pos.2 (by linarith [hlt u])
  let G : ↥({north}ᶜ : Set S2) → ℂ := fun u =>
    ⟨((u : S2) : EuclideanSpace ℝ (Fin 3)) 0 / (2 * t u),
      ((u : S2) : EuclideanSpace ℝ (Fin 3)) 1 / (2 * t u)⟩
  have hGn : ∀ u, Complex.normSq (G u) = (1 + ((u : S2) : EuclideanSpace ℝ (Fin 3)) 2) / 2 :=
    fun u => by
      have ht : t u ^ 2 = (1 - ((u : S2) : EuclideanSpace ℝ (Fin 3)) 2) / 2 :=
        Real.sq_sqrt (by linarith [hlt u])
      have := htpos u
      simp only [G, Complex.normSq_apply]
      field_simp
      nlinarith [hsq (u : S2)]
  have hGD : ∀ u, G u ∈ Metric.closedBall (0 : ℂ) 1 := fun u => by
    rw [mem_closedBall_zero_iff]
    have := hGn u
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg (G u), hlt u]
  have hGc : Continuous G := by
    have hcoord : ∀ i : Fin 3, Continuous fun u : ↥({north}ᶜ : Set S2) =>
        ((u : S2) : EuclideanSpace ℝ (Fin 3)) i := fun i => by fun_prop
    have hre : Continuous fun u : ↥({north}ᶜ : Set S2) =>
        ((u : S2) : EuclideanSpace ℝ (Fin 3)) 0 / (2 * t u) :=
      (hcoord 0).div (by fun_prop) fun u => (mul_pos two_pos (htpos u)).ne'
    have him : Continuous fun u : ↥({north}ᶜ : Set S2) =>
        ((u : S2) : EuclideanSpace ℝ (Fin 3)) 1 / (2 * t u) :=
      (hcoord 1).div (by fun_prop) fun u => (mul_pos two_pos (htpos u)).ne'
    exact (Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk him)).congr fun u => rfl
  refine ⟨π, north, hnorth, ⟨fun u => ⟨G u, hGD u⟩, hGc.subtype_mk _⟩, fun u => ?_, ?_⟩
  · have hst : s ⟨G u, hGD u⟩ = t u := by
      simp only [s, t, hGn]
      ring_nf
    refine Subtype.ext (PiLp.ext fun i => ?_)
    have := htpos u
    fin_cases i
    · simp [π, P, hst, G]; field_simp
    · simp [π, P, hst, G]; field_simp
    · simp [π, P, hGn]; ring
  · intro u v hv
    have h2 : 2 * Complex.normSq (v : ℂ) - 1 = ((u : S2) : EuclideanSpace ℝ (Fin 3)) 2 := by
      rw [← hv]; simp [π, P]
    have hst : s v = t u := by
      simp only [s, t, ← h2]
      ring_nf
    have := htpos u
    refine Subtype.ext (Complex.ext ?_ ?_)
    · show _ = ((u : S2) : EuclideanSpace ℝ (Fin 3)) 0 / (2 * t u)
      rw [eq_div_iff (mul_pos two_pos this).ne', ← hst,
        show ((u : S2) : EuclideanSpace ℝ (Fin 3)) 0 = P v 0 by rw [← hv]; rfl]
      simp [P]; ring
    · show _ = ((u : S2) : EuclideanSpace ℝ (Fin 3)) 1 / (2 * t u)
      rw [eq_div_iff (mul_pos two_pos this).ne', ← hst,
        show ((u : S2) : EuclideanSpace ℝ (Fin 3)) 1 = P v 1 by rw [← hv]; rfl]
      simp [P]; ring

/-- The class of a capped surface generates the second homology of zero surgery. -/
theorem IsCappedOffSurface.zmultiples_eq_top {N : Type} [TopologicalSpace N] {K : Set SphereThree}
    (hN : IsZeroSurgery K N) {τ : SolidTorus → SphereThree} {A : Set SphereThree} {Q : Set N}
    (hQ : IsCappedOffSurface τ A Q) (hQc : IsConnected Q) {c : singularHomology 2 Q} (hc : IsFundamentalClass 2 Q c) :
    AddSubgroup.zmultiples
      (singularHomologyMap 2 ⟨Subtype.val, continuous_subtype_val⟩ c) = ⊤ := by
  classical
  obtain ⟨-, hτ, j, h, hfill, -, -, hQ⟩ := hQ
  obtain ⟨π, north, hπ, g, hg, hguniq⟩ := exists_discCollapse
  have hh := hfill.isClosedEmbedding_solidTorus ()
  let e := hh.isEmbedding.toHomeomorph
  let F : N → S2 := fun n => if hn : n ∈ range (h ()) then π (e.symm ⟨n, hn⟩).2 else north
  have hFh : ∀ p, F (h () p) = π p.2 := fun p => by
    simp only [F, dif_pos (mem_range_self p)]
    exact congrArg (fun q => π q.2) (e.symm_apply_apply p)
  have hFj : ∀ n ∈ range j, F n = north := fun n hn => by
    by_cases hnh : n ∈ range (h ())
    · obtain ⟨-, ⟨t, rfl⟩, rfl⟩ := (hfill.inter_eq ()).subset ⟨hn, hnh⟩
      rw [hFh]
      exact (hπ _).2 (by simp [SolidTorus.boundaryMap, Circle.norm_coe])
    · exact dif_neg hnh
  have hF : Continuous F := by
    rw [← continuousOn_univ, ← show range j ∪ range (h ()) = univ by
      rw [← hfill.union_eq_univ]
      exact congrArg _ (Set.ext fun _ => ⟨fun hy => mem_iUnion.2 ⟨(), hy⟩, fun hy =>
        (mem_iUnion.1 hy).choose_spec⟩)]
    refine ContinuousOn.union_of_isClosed (continuousOn_const.congr hFj) ?_
      hfill.isClosedEmbedding.isClosed_range hh.isClosed_range
    rw [continuousOn_iff_continuous_domRestrict]
    exact (π.continuous.comp (continuous_snd.comp e.symm.continuous)).congr fun x =>
      (show F (x : N) = π (e.symm x).2 from dif_pos x.2).symm
  let ι : C(Q, N) := ⟨Subtype.val, continuous_subtype_val⟩
  let P : C(N, S2) := ⟨F, hF⟩
  obtain ⟨σ, hσ⟩ := exists_isFundamentalClass_sphere
  have : ConnectedSpace Q := isConnected_iff_connectedSpace.1 hQc
  have : ConnectedSpace S2 :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  let x₀ : Q := ⟨h () (1, ⟨0, by simp⟩), hQ.symm.subset (Or.inr ⟨_, rfl, rfl⟩)⟩
  have hx₀ : P (ι x₀) ≠ north := fun he => by
    simpa using (hπ _).1 ((hFh _).symm.trans he)
  have hfund := hc.map_of_section hσ (P.comp ι) isOpen_compl_singleton (x := x₀) hx₀
    (fun x' he => ?_)
    ⟨fun u => ⟨h () (1, g u), hQ.symm.subset (Or.inr ⟨_, rfl, rfl⟩)⟩,
      (hh.continuous.comp (by fun_prop)).subtype_mk _⟩
    fun u => (hFh _).trans (hg u)
  · obtain ⟨e₂⟩ := hN.nonempty_singularHomology_two_equiv
    set β := singularHomologyMap 2 ι c
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k • e₂.symm 1 = β := ⟨e₂ β, e₂.injective (by simp)⟩
    obtain ⟨m, hm⟩ := hfund.bijective.2 (singularHomologyMap 2 P (e₂.symm 1))
    have hm' : m • singularHomologyMap 2 P β = singularHomologyMap 2 P (e₂.symm 1) := by
      rw [← singularHomologyMap_comp]; exact hm
    have hkm : (k * m) • singularHomologyMap 2 P β = (1 : ℤ) • singularHomologyMap 2 P β := by
      rw [one_zsmul, mul_zsmul, hm', ← map_zsmul, hk]
    have h1 : k * m = 1 := by
      rw [← singularHomologyMap_comp] at hkm
      exact hfund.bijective.1 hkm
    refine (AddSubgroup.eq_top_iff' _).2 fun a => ⟨m * e₂ a, ?_⟩
    show (m * e₂ a) • β = a
    refine e₂.injective ?_
    rw [map_zsmul, ← hk, map_zsmul, AddEquiv.apply_symm_apply]
    simp only [smul_eq_mul]
    linear_combination e₂ a * h1
  · obtain ⟨x', hx'⟩ := x'
    have hne : F x' ≠ north := fun h' => hx₀ (he.symm.trans h')
    rcases hQ.subset hx' with ⟨y, -, rfl⟩ | ⟨⟨u, v⟩, hu, rfl⟩
    · exact absurd (hFj _ ⟨y, rfl⟩) hne
    · obtain rfl : u = 1 := hu
      refine Subtype.ext (congrArg (fun w => h () (1, w)) ?_)
      have h1 := hguniq ⟨_, hx₀⟩ v ((hFh _).symm.trans he)
      have h0 := hguniq ⟨_, hx₀⟩ ⟨0, by simp⟩ ((hFh (1, ⟨0, by simp⟩)).symm)
      exact h1.trans h0.symm

end Canon

end
