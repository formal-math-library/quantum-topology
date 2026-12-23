/-
A regular fibre carried onto a round torus about an exceptional fibre.
-/
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.Lemmas.Manifold3.SeifertIsotopy.CoreSlope
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Charts
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RegularExterior

/-!
# A regular fibre on a torus level

In a small fibration let a homeomorphism carry a regular fibre onto the torus of a round tube
about an exceptional fibre. The curve does not contract, and it is not isotopic to the core, as
the complement of a regular fibre is not that of an exceptional one. So it runs at least twice
along the tube. The group of its complement has a central element other than one, so the slope of
the curve is a power of the fibre there, and the curve is a fibre of that torus.

## Main results

* `Manifold3.SeifertFibration.exists_isotopic_image_regular_of_subset_torus`
-/

open Set Function Topology Metric FundamentalGroup NormalSurfaces.SeifertClass
open scoped Manifold

noncomputable section

universe u

namespace Manifold3.SeifertFibration

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol}

/-- A regular fibre is carried onto a curve of winding at least two on the torus of a tube about
an exceptional fibre only if the curve has the slope of the fibres of that torus. -/
theorem slope_eq_of_regular_cable (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (hsmall : I.IsSmallBase) {V : S.FibredTube} (hV : V.α = 1) {p : ℤ} {n : ℕ}
    {φ : ℂ × Circle → M} (hφ : S.IsTube p n φ) (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) {P Q : ℤ}
    (hP : 2 ≤ P) (hPQ : IsCoprime P Q) (g : M ≃ₜ M)
    (hg : g '' V.core = range fun z : Circle => φ ((r : ℂ) * ((z ^ Q : Circle) : ℂ), z ^ P)) :
    Q = p ∧ P = n := by
  obtain ⟨x, _, _, z, hz, hzfin, -⟩ := exists_regularExterior hI hS hsmall V hV
  obtain ⟨E, v, c, F, G, _, eG, j, c', hv, hc, ⟨s, -, hFs⟩, hminf, hpush⟩ :=
    exists_cable_group hI hS hsmall (W := hφ.toFibredTube hr) hn (isOpenEmbedding_scale hφ hr)
      (core_toFibredTube hφ hr) hP hPQ g hg x
  obtain ⟨hq', hr', -⟩ := E.two_le hI
  set m := FundamentalGroup.map (boundaryMap E.tube E.boundary_mem) (1, 1) v with hm
  have hG := E.isTwoConeGroup.map_mulEquiv eG.symm
  have htop : Subgroup.zpowers (eG.symm m) ≠ ⊤ := by
    intro h
    have hc : ∀ a b : G, a * b = b * a := fun a b => by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1
        (h ▸ Subgroup.mem_top a : a ∈ Subgroup.zpowers (eG.symm m))
      obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1
        (h ▸ Subgroup.mem_top b : b ∈ Subgroup.zpowers (eG.symm m))
      rw [← zpow_add, ← zpow_add, add_comm]
    obtain ⟨π, hx, -, hh, -, -⟩ := hG.exists_proj
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (hG.mem_zpowers_of_mem_center hq' hr'
      (Subgroup.mem_center_iff.2 fun a => hc a (eG.symm E.x)))
    have h1 := congrArg π hl
    rw [map_zpow, hh, one_zpow, hx, eq_comm, coneElem] at h1
    have : Fact (1 < E.q) := ⟨by omega⟩
    have h2 := Monoid.CoprodI.of_injective (M := ConeFactor E.q E.r) false
      (h1.trans (map_one _).symm)
    exact one_ne_zero (congrArg Multiplicative.toAdd h2 : (1 : ZMod E.q) = 0)
  let e := Shrink.mulEquiv (α := FundamentalGroup ↥V.coreᶜ x)
  have hz' : e.symm z ∈ Subgroup.center (Shrink.{0} (FundamentalGroup ↥V.coreᶜ x)) :=
    Subgroup.mem_center_iff.2 fun a => by
      rw [← e.symm_apply_apply a, ← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz]
  obtain ⟨k, hzk, hk⟩ := hpush.exists_zpow_eq_of_mem_center
    (fun h => hminf (by simpa using eG.toMonoidHom.isOfFinOrder h))
    (by rw [abs_of_pos (by omega)]; exact hP) htop hz'
  have hk0 : k ≠ 0 := by
    rintro rfl
    refine hzfin ?_
    rw [zpow_zero, map_one] at hzk
    rw [← e.apply_symm_apply z, hzk, map_one]
    exact IsOfFinOrder.one
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hG.mem_zpowers_of_mem_center hq' hr' hk)
  have hi' : E.h ^ i = m ^ k := by simpa using congrArg eG hi
  rw [hm] at hi'
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (E.mem_zpowers_of_zpow_mem hI v hk0 ⟨i, hi'⟩)
  -- the slope of the fibre on the small torus
  set σ : ℤ := (E.sign : ℤ)
  have hσ : σ * σ = 1 := by rcases Int.units_eq_one_or E.sign with h | h <;> simp [σ, h]
  set L := -(σ * l)
  have hvL : v = torusClass (1, 1) E.tube.p E.tube.α ^ L := by
    refine mul_inv_eq_one.1 (E.eq_one_of_map_eq_one hI ?_)
    rw [map_mul, map_inv, map_zpow, E.map_fibre, ← zpow_mul, mul_inv_eq_one, ← hl]
    congr 1
    linear_combination (-l) * hσ
  rw [torusClass_zpow] at hvL
  have hcl := (Torus.representsLoop_iff_torusEquiv c v).1 hv
  rw [hvL] at hcl
  replace hcl := (torusEquiv_torusClass (1, 1) _ _).symm.trans hcl
  rw [Prod.mk.injEq, Multiplicative.ofAdd.injective.eq_iff,
    Multiplicative.ofAdd.injective.eq_iff] at hcl
  obtain ⟨d, hd⟩ := hφ.exists_loopClass_comp_fibre E.tube.isTube_openTube hr.ne' F hFs
  obtain ⟨A, hA, -⟩ := Torus.exists_homotopic_monomialMap F
  rw [Torus.loopClass_comp_of_homotopic hA, Torus.loopClass_slopeMap] at hd
  have hc' := Torus.loopClass_eq_of_homotopic hc
  rw [Torus.loopClass_slopeMap, Torus.loopClass_comp_of_homotopic hA,
    show Torus.loopClass c = L • ![E.tube.p, (E.tube.α : ℤ)] by
      ext i
      fin_cases i
      · simpa [mul_comm] using hcl.1.symm
      · simpa [mul_comm] using hcl.2.symm,
    Matrix.mulVec_smul, hd, smul_smul] at hc'
  have h0 : Q = L * d * p := by simpa using congrFun hc' 0
  have h1 : P = L * d * n := by simpa using congrFun hc' 1
  have hK : L * d = 1 := by
    rcases Int.isUnit_iff.1 (hPQ.isUnit_of_dvd' ⟨_, h1⟩ ⟨_, h0⟩) with h | h
    · exact h
    · rw [h] at h1
      omega
  exact ⟨by rw [h0, hK, one_mul], by rw [h1, hK, one_mul]⟩

/-- **A regular fibre on a round torus about an exceptional fibre.** Its image is isotopic to a
regular fibre. -/
theorem exists_isotopic_image_regular_of_subset_torus (hI : I.IsNormalised)
    (hS : S.HasInvariants o I) (hsmall : I.IsSmallBase) (f : M ≃ₜ M) (V : S.FibredTube)
    (hV : V.α = 1) {p : ℤ} {n : ℕ} {φ : ℂ × Circle → M} (hφ : S.IsTube p n φ) (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) (hsub : f '' V.core ⊆ φ '' {a | ‖a.1‖ = r}) :
    ∃ W : S.FibredTube, W.α = 1 ∧ ∃ h : M ≃ₜ M,
      Homeomorph.IsotopicThrough ⊤ h 1 ∧ h '' (f '' V.core) = W.core := by
  have he := isOpenEmbedding_scale hφ hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  obtain ⟨h₁, hh₁, P, Q, hPQ, hP, himage⟩ := exists_isotopic_linear_curve f V
    (not_nullhomotopic_coreLoop_regular hI hS hsmall V hV) hr he hsub
  rcases hP.eq_or_lt with rfl | h2
  · obtain ⟨h₂, -, hh₂c⟩ := SeifertIsotopy.exists_isotopic_image_eq_core he (Or.inl rfl) Q
    have hcore : (f.trans (h₁.trans h₂)) '' V.core = (hφ.toFibredTube hr).core := by
      rw [show ⇑(f.trans (h₁.trans h₂)) = h₂ ∘ (f.trans h₁) from rfl, image_comp, himage,
        core_toFibredTube hφ hr]
      refine hh₂c.trans (Subset.antisymm (range_subset_iff.2 fun v => ⟨(0, v), rfl, rfl⟩) ?_)
      rintro _ ⟨⟨w, v⟩, hw, rfl⟩
      exact ⟨v, congrArg φ (Prod.ext (by simp [show w = 0 from hw]) rfl)⟩
    exact (isEmpty_compl_homeomorph hI hS hsmall hV (W := hφ.toFibredTube hr) hn).elim
      ((f.trans (h₁.trans h₂)).subtype fun a => by
        rw [mem_compl_iff, mem_compl_iff, ← hcore,
          (f.trans (h₁.trans h₂)).injective.mem_set_image])
  obtain ⟨hQ, hPn⟩ := slope_eq_of_regular_cable hI hS hsmall hV hφ hn hr h2 hPQ _ himage
  subst hQ hPn
  obtain ⟨ψ, hψ, hψ0⟩ := S.exists_isTube_one_of_mem_regularPart
    (x := φ ((r : ℂ), 1)) (hφ.mem_regularPart_of_ne_zero hr0)
  refine ⟨hψ.toFibredTube one_pos, rfl, h₁, hh₁, ?_⟩
  rw [← image_comp, show ⇑h₁ ∘ ⇑f = f.trans h₁ from rfl, himage]
  ext y
  rw [FibredTube.mem_core_iff,
    show (hψ.toFibredTube one_pos).centre = ψ (((1 : ℝ) : ℂ) * 0, 1) from rfl, mul_zero, hψ0,
    eq_comm, S.fibreMk_eq_iff, hφ.rel_iff]
  simp [tubeAct, mul_comm, eq_comm]

end Manifold3.SeifertFibration

end
