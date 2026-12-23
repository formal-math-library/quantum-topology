import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.FurtherTheorems.Manifold.CoordinateDomain

/-!
# Charts of the part of a submanifold in a slab

Let `N` be given by local equations near the part `K` of it in the slab `a ≤ H ≤ b` of a linear
form `H`, with a tangent vector on which `H` is `1` at the points of the two ends.  Then `K` has
charts in the half-space, in which the points of the ends are those with vanishing first
coordinate.

## Main results

* `StableMappingClass.HomSpaces.exists_domainChart_slab`
* `StableMappingClass.HomSpaces.boundary_eq_of_slabChart`
-/

open Set Filter Topology Function Module Manifold HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

/-- A surjective linear map `G'` from a space of dimension `n + dim F` onto `F` can be completed
by a linear map `π` to `ℝⁿ` to a linear isomorphism `v ↦ (π v, G' v)` onto `ℝⁿ × F`. -/
private theorem exists_continuousLinearEquiv_prod_of_surjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {n : ℕ}
    (hE : finrank ℝ E = n + finrank ℝ F)
    {G' : E →L[ℝ] F} (hG' : Function.Surjective G') :
    ∃ (π : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × F),
      (T : E →L[ℝ] EuclideanSpace ℝ (Fin n) × F) = π.prod G' := by
  set K : Submodule ℝ E := LinearMap.ker (G' : E →ₗ[ℝ] F) with hK
  have hKn : finrank ℝ K = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (G' : E →ₗ[ℝ] F)
    rw [LinearMap.range_eq_top.2 hG', finrank_top, ← hK, hE] at h1
    exact Nat.add_left_cancel (h1.trans (Nat.add_comm _ _))
  let ψ : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofFinrankEq K (EuclideanSpace ℝ (Fin n)) (by rw [hKn, finrank_euclideanSpace_fin])
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  let π₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (ψ : K →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ P
  let T₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × F := π₀.prod (G' : E →ₗ[ℝ] F)
  have hinj : Function.Injective T₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : π₀ v = 0 := congrArg Prod.fst hv
    have h2 : G' v = 0 := congrArg Prod.snd hv
    have hvK : v ∈ K := h2
    have h3 : P v = ⟨v, hvK⟩ := by
      have := congrArg (fun f : K →ₗ[ℝ] K => f ⟨v, hvK⟩) hP
      exact this
    have h4 : ψ (P v) = 0 := h1
    rw [h3] at h4
    have h5 : (⟨v, hvK⟩ : K) = 0 := ψ.map_eq_zero_iff.1 h4
    exact congrArg Subtype.val h5
  have hfin : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin n) × F) := by
    rw [hE, finrank_prod, finrank_euclideanSpace_fin]
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × F :=
    (LinearMap.linearEquivOfInjective T₀ hinj hfin).toContinuousLinearEquiv
  refine ⟨LinearMap.toContinuousLinearMap π₀, T, ?_⟩
  ext v
  · rfl
  · rfl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {m c : ℕ} {N K O : Set V} {x : V} {F : V → Fin c → ℝ}

/-- Near a point with an equation for `N` at which `K` agrees with `N`, the set `K` has a chart in
the open half-space. -/
theorem exists_domainChart_of_agree (hF : IsLocalEquation N x F)
    (hdim : c + (m + 1) = finrank ℝ V) (hO : IsOpen O) (hxO : x ∈ O)
    (hK : ∀ y ∈ O, y ∈ K ↔ y ∈ N) :
    ∃ C : DomainChart (𝓡∂ (m + 1)) K, x ∈ C.source ∧ 0 < C.coord x 0 := by
  obtain ⟨hFs, hsurj, U, hU, hxU, hNU⟩ := hF
  obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective (n := m + 1)
    (by rw [finrank_fin_fun]; omega) hsurj
  let b : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1 - π x
  let f : V → EuclideanSpace ℝ (Fin (m + 1)) × (Fin c → ℝ) := fun y => (π y + b, F y)
  have hb : (π x + b) 0 = 1 := by simp [b]
  have hopen : IsOpen (O ∩ U ∩ {y | 0 < (π y + b) 0}) :=
    (hO.inter hU).inter (isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.comp
        (π.continuous.add continuous_const)))
  have hf : ContDiff ℝ ∞ f := (π.contDiff.add contDiff_const).prodMk hFs
  obtain ⟨C, hC, hCx⟩ := Manifold.exists_domainChart_of_coordinates (K := K) hf
    (hT ▸ (π.hasFDerivAt.add_const b).prodMk ((hFs.differentiable (by simp)) x).hasFDerivAt)
    hopen ⟨⟨hxO, hxU⟩, show 0 < (π x + b) 0 by rw [hb]; exact one_pos⟩ fun y hy => by
      rw [hK y hy.1.1]
      refine ⟨fun hN => ⟨?_, hy.2.le⟩, fun h => ?_⟩
      · exact ((Set.ext_iff.1 hNU y).1 ⟨hN, hy.1.2⟩).1
      · exact ((Set.ext_iff.1 hNU y).2 ⟨h.1, hy.1.2⟩).1
  refine ⟨C, hC, ?_⟩
  rw [hCx, show (f x).1 0 = 1 from hb]
  exact one_pos

/-- Near a point with an equation for `N` at which `K` is cut out of `N` by an inequality with
surjective differential on the tangent space, the set `K` has a chart in the half-space with the
point on its edge. -/
theorem exists_domainChart_of_cut (hF : IsLocalEquation N x F)
    (hdim : c + (m + 1) = finrank ℝ V) (hO : IsOpen O) (hxO : x ∈ O) (L : V →L[ℝ] ℝ) (t : ℝ)
    (hx : L x = t) {v : V} (hv : fderiv ℝ F x v = 0) (hLv : L v = 1)
    (hK : ∀ y ∈ O, y ∈ K ↔ y ∈ N ∧ t ≤ L y) :
    ∃ C : DomainChart (𝓡∂ (m + 1)) K, x ∈ C.source ∧ C.coord x 0 = 0 := by
  obtain ⟨hFs, hsurj, U, hU, hxU, hNU⟩ := hF
  have hs : Surjective ((fderiv ℝ F x).prod L) := fun ⟨y, h⟩ => by
    obtain ⟨e, he⟩ := hsurj y
    exact ⟨e + (h - L e) • v, Prod.ext (by simp [hv, he]) (by simp [hLv])⟩
  obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective (n := m)
    (by rw [finrank_prod, finrank_fin_fun, finrank_self]; omega) hs
  let C₀ : (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin m) ℝ)).trans
      ((Fin.consEquivL ℝ fun _ : Fin (m + 1) => ℝ).trans
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm)
  have hC₀ : ∀ p, C₀ p 0 = p.1 := fun p => rfl
  let R : (EuclideanSpace ℝ (Fin m) × (Fin c → ℝ) × ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) × (Fin c → ℝ) :=
    ((((ContinuousLinearEquiv.refl ℝ _).prodCongr
      (ContinuousLinearEquiv.prodComm ℝ (Fin c → ℝ) ℝ)).trans
      (ContinuousLinearEquiv.prodAssoc ℝ _ ℝ (Fin c → ℝ)).symm).trans
        ((ContinuousLinearEquiv.prodComm ℝ _ ℝ).prodCongr
          (ContinuousLinearEquiv.refl ℝ (Fin c → ℝ)))).trans
        (C₀.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin c → ℝ)))
  let f : V → EuclideanSpace ℝ (Fin (m + 1)) × (Fin c → ℝ) := fun y => R (π y, F y, L y - t)
  have hA : HasFDerivAt f ((T.trans R : V ≃L[ℝ] _) : V →L[ℝ] _) x := by
    have h1 := R.hasFDerivAt.comp x (π.hasFDerivAt.prodMk
      (((hFs.differentiable (by simp)) x).hasFDerivAt.prodMk (L.hasFDerivAt.sub_const t)))
    rw [← hT] at h1
    exact h1
  obtain ⟨C, hC, hCx⟩ := Manifold.exists_domainChart_of_coordinates (K := K)
    (R.contDiff.comp (π.contDiff.prodMk (hFs.prodMk (L.contDiff.sub contDiff_const)))) hA
    (hO.inter hU) ⟨hxO, hxU⟩ fun y hy => by
      rw [hK y hy.1]
      refine and_congr ⟨fun hN => ((Set.ext_iff.1 hNU y).1 ⟨hN, hy.2⟩).1,
        fun h => ((Set.ext_iff.1 hNU y).2 ⟨h, hy.2⟩).1⟩ sub_nonneg.symm
  refine ⟨C, hC, ?_⟩
  rw [hCx]
  show L x - t = 0
  rw [hx, sub_self]

variable {H : V →L[ℝ] ℝ} {a b : ℝ}

/-- **The charts of a slab of a submanifold.**  The points of the ends are those with vanishing
first coordinate. -/
theorem exists_domainChart_slab (hab : a < b) (hK : ∀ y, y ∈ K ↔ y ∈ N ∧ H y ∈ Icc a b)
    (hN : ∀ y ∈ K, ∃ (c : ℕ) (F : V → Fin c → ℝ), c + (m + 1) = finrank ℝ V ∧
      IsLocalEquation N y F)
    (hv : ∀ y ∈ K, H y = a ∨ H y = b → ∃ v ∈ tangentSpace N y, H v = 1) (x : K) :
    ∃ C : DomainChart (𝓡∂ (m + 1)) K, (x : V) ∈ C.source ∧
      (0 < C.coord x 0 ↔ H x ∈ Ioo a b) := by
  obtain ⟨c, F, hc, hF⟩ := hN x x.2
  obtain ⟨hxN, hxI⟩ := (hK x).1 x.2
  have hker : ∀ v ∈ tangentSpace N (x : V), fderiv ℝ F x v = 0 := fun v hv' => by
    have := tangentSpace_le_ker hF hv'
    simpa using this
  rcases hxI.1.eq_or_lt with ha | ha
  · obtain ⟨v, hvT, hHv⟩ := hv x x.2 (Or.inl ha.symm)
    obtain ⟨C, hC, hC0⟩ := exists_domainChart_of_cut (K := K) (m := m) hF hc
      (O := {y | H y < b}) (isOpen_lt H.continuous continuous_const)
      (show H x < b by rw [← ha]; exact hab) H a ha.symm (hker v hvT) hHv fun y hy =>
      (hK y).trans (and_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, le_of_lt hy⟩⟩)
    exact ⟨C, hC, iff_of_false (by rw [hC0]; exact lt_irrefl 0) fun h => h.1.ne ha⟩
  rcases hxI.2.eq_or_lt with hb | hb
  · obtain ⟨v, hvT, hHv⟩ := hv x x.2 (Or.inr hb)
    obtain ⟨C, hC, hC0⟩ := exists_domainChart_of_cut (K := K) (m := m) hF hc
      (O := {y | a < H y}) (isOpen_lt continuous_const H.continuous) ha (-H) (-b)
      (by simp [hb]) (v := -v) (by rw [map_neg, hker v hvT, neg_zero]) (by simp [hHv])
      fun y hy => (hK y).trans (and_congr_right fun _ =>
        ⟨fun h => by simpa using h.2, fun h => ⟨le_of_lt hy, by simpa using h⟩⟩)
    exact ⟨C, hC, iff_of_false (by rw [hC0]; exact lt_irrefl 0) fun h => h.2.ne hb⟩
  obtain ⟨C, hC, hC0⟩ := exists_domainChart_of_agree (K := K) (m := m) hF hc
    (O := {y | H y ∈ Ioo a b}) (isOpen_Ioo.preimage H.continuous) ⟨ha, hb⟩
    fun y hy => (hK y).trans (and_iff_left (Ioo_subset_Icc_self hy))
  exact ⟨C, hC, iff_of_true hC0 ⟨ha, hb⟩⟩

omit [FiniteDimensional ℝ V] in
/-- With such charts the boundary consists of the two ends. -/
theorem boundary_eq_of_slabChart (hK : ∀ y ∈ K, H y ∈ Icc a b)
    (hc : ∀ x : K, ∃ C : DomainChart (𝓡∂ (m + 1)) K, (x : V) ∈ C.source ∧
      (0 < C.coord x 0 ↔ H x ∈ Ioo a b)) :
    letI := DomainChart.chartedSpace (fun x => (hc x).imp fun _ h => h.1)
    (𝓡∂ (m + 1)).boundary K = {x : K | H x = a ∨ H x = b} := by
  let _ := DomainChart.chartedSpace (fun x => (hc x).imp fun _ h => h.1)
  ext x
  obtain ⟨C, hxC, hC⟩ := hc x
  show (𝓡∂ (m + 1)).IsBoundaryPoint x ↔ _
  rw [(𝓡∂ (m + 1)).isBoundaryPoint_iff_not_isInteriorPoint,
    DomainChart.isInteriorPoint_iff (fun x => (hc x).imp fun _ h => h.1) C x hxC,
    interior_range_modelWithCornersEuclideanHalfSpace]
  show ¬ 0 < C.coord x 0 ↔ H x = a ∨ H x = b
  rw [hC, mem_Ioo, not_and_or, not_lt, not_lt]
  have := hK x x.2
  constructor
  · rintro (h | h)
    exacts [.inl (le_antisymm h this.1), .inr (le_antisymm this.2 h)]
  · rintro (h | h)
    exacts [.inl h.le, .inr h.ge]

end StableMappingClass.HomSpaces
