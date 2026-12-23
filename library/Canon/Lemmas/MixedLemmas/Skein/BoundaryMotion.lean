/-
Isotopies of a surface that slide points along its boundary.
-/
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.SurfaceDiagram.Image
import Canon.Lemmas.MixedLemmas.Skein.EndFlow

/-!
# Slides along the boundary of a surface

Two points of a connected piece of the boundary of a surface which avoids a closed set `K` are
exchanged by an isotopy of the surface which fixes every point of `K`.

## Main definitions and results

* `MixedLemmas.Skein.IsSlide K φ`: the diffeomorphism `φ` of the surface is the end of an isotopy
  from the identity which fixes every point of `K`.
* `MixedLemmas.Skein.exists_isSlide_of_isPreconnected`: slides along the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Function _root_.Skein _root_.Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {K K' : Set F}
  {φ ψ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F}

/-- The diffeomorphism `φ` of the surface is the end of an isotopy of the surface which starts at
the identity and fixes every point of `K` at all times. -/
def IsSlide (K : Set F) (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) : Prop :=
  ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
    (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧ (∀ t, ∀ b ∈ K, Φ (t, b) = (t, b)) ∧
      ∀ p, Φ (1, p) = (1, φ p)

namespace IsSlide

/-- The identity is a slide. -/
theorem refl (K : Set F) : IsSlide K (Diffeomorph.refl (𝓡∂ 2) F ∞) :=
  ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

/-- The composite of two slides is a slide. -/
theorem trans (hφ : IsSlide K φ) (hψ : IsSlide K ψ) : IsSlide K (φ.trans ψ) := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := hφ
  obtain ⟨Ψ, k1, k2, k3, k4⟩ := hψ
  exact ⟨Φ.trans Ψ, fun x => (k1 _).trans (h1 x), fun p => (congrArg Ψ (h2 p)).trans (k2 p),
    fun t b hb => (congrArg Ψ (h3 t b hb)).trans (k3 t b hb),
    fun p => (congrArg Ψ (h4 p)).trans (k4 _)⟩

/-- A slide fixing a set fixes every smaller set. -/
theorem mono (hφ : IsSlide K φ) (hK : K' ⊆ K) : IsSlide K' φ := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := hφ
  exact ⟨Φ, h1, h2, fun t b hb => h3 t b (hK hb), h4⟩

/-- A slide fixes the points of the set. -/
theorem apply_eq (hφ : IsSlide K φ) {b : F} (hb : b ∈ K) : φ b = b := by
  obtain ⟨Φ, -, -, h3, h4⟩ := hφ
  exact (Prod.ext_iff.1 ((h4 b).symm.trans (h3 1 b hb))).2

/-- A slide preserves every orientation of the surface. -/
theorem preserves [IsManifold (𝓡∂ 2) ∞ F] (hφ : IsSlide K φ) (o : Manifold.Orientation (𝓡∂ 2) F) :
    o.Preserves o φ := by
  obtain ⟨Φ, h1, h2, -, h4⟩ := hφ
  have h := o.preserves_of_diffeomorph_family (fun t => SurfaceDiagram.timeDiffeo Φ h1 t)
    (contMDiff_snd.comp Φ.contMDiff) (Diffeomorph.ext fun p => congrArg Prod.snd (h2 p)) 1
  have he : φ = SurfaceDiagram.timeDiffeo Φ h1 1 :=
    Diffeomorph.ext fun p => (congrArg Prod.snd (h4 p)).symm
  rwa [he]

/-- A slide fixing the marked points carries every link diagram to an isotopic one. -/
theorem isotopicB [IsManifold (𝓡∂ 2) ∞ F] (hφ : IsSlide K φ) {D D' : SurfaceDiagram K}
    (h : SurfaceDiagram.IsImage φ D D') : D.IsotopicB D' := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := hφ
  have he : φ = SurfaceDiagram.timeDiffeo Φ h1 1 :=
    Diffeomorph.ext fun p => (congrArg Prod.snd (h4 p)).symm
  exact SurfaceDiagram.IsImage.isotopic Φ h1 h2 h3 (he ▸ h)

end IsSlide

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Boundary points near the origin of a half-plane chart which avoids a set are exchanged by slides
fixing the set. -/
theorem exists_isSlide_of_chart {κ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (hκ : SurfaceDiagram.IsSmoothChart (𝓡∂ 2) κ) (hκt : κ.target = univ)
    (hK : Disjoint κ.source K) {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, IsSlide K φ ∧
      φ (κ.symm (halfPoint 0 a)) = κ.symm (halfPoint 0 b) := by
  obtain ⟨T, C, hT, hC, h0, hadd, hfix, -, htr⟩ := exists_halfPlaneFlow (R := 4) (by norm_num)
  have hTT : ∀ t z, T (-t) (T t z) = z := fun t z => by rw [← hadd, neg_add_cancel, h0]
  have hab : T (b - a) (halfPoint 0 a) = halfPoint 0 b := by
    rw [abs_le] at ha hb
    rcases le_total a b with h | h
    · rw [htr _ 0 a ⟨sub_nonneg.2 h, by linarith⟩ ⟨le_rfl, two_pos.le⟩ (abs_le.2 ha),
        add_sub_cancel]
    · have h1 := htr (a - b) 0 b ⟨sub_nonneg.2 h, by linarith⟩ ⟨le_rfl, two_pos.le⟩ (abs_le.2 hb)
      rw [add_sub_cancel] at h1
      rw [← h1, ← neg_sub a b, hTT]
  have hmem : ∀ z, z ∈ κ.symm.source := fun z => hκt.ge (mem_univ z)
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞC⟩ := Manifold.exists_diffeomorph_family_implant (q := κ.symm)
    (fun z w h => κ.symm.injOn (hmem z) (hmem w) h) (fun z => ⟨⟨κ.symm.toPartialEquiv,
      κ.symm.open_source, κ.symm.open_target, hκ.2, hκ.1⟩, hmem z, Set.eqOn_refl _ _⟩) hC hT
    (l := fun t => T (-t)) (hT.comp (contMDiff_fst.neg.prodMk contMDiff_snd))
    (fun t z => by rw [← hadd, add_neg_cancel, h0]) hTT h0 hfix
  have hinv : ∀ t x, Ξ (-t) (Ξ t x) = x := fun t x => by
    by_cases hx : x ∈ κ.symm '' C
    · obtain ⟨z, -, rfl⟩ := hx
      rw [hΞq, hΞq, hTT]
    · rw [hΞC t x hx, hΞC _ x hx]
  have hsm : ∀ c : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
      fun p : ℝ × F => (p.1, Ξ (p.1 * c) p.2) := fun c =>
    contMDiff_fst.prodMk (hΞ.comp ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd))
  let Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F) :=
    { toFun := fun p => (p.1, Ξ (p.1 * (b - a)) p.2)
      invFun := fun p => (p.1, Ξ (p.1 * (a - b)) p.2)
      left_inv := fun p => Prod.ext rfl (by beta_reduce; rw [← neg_sub b a, mul_neg, hinv])
      right_inv := fun p => Prod.ext rfl (by beta_reduce; rw [← neg_sub a b, mul_neg, hinv])
      contMDiff_toFun := hsm _
      contMDiff_invFun := hsm _ }
  refine ⟨Ξ (b - a), ⟨Φ, fun x => rfl, fun p => Prod.ext rfl ?_, fun t b hb => Prod.ext rfl ?_,
    fun p => Prod.ext rfl ?_⟩, by rw [hΞq, hab]⟩
  · exact (congrArg (Ξ · p) (zero_mul _)).trans (hΞ0 p)
  · refine hΞC _ b ?_
    rintro ⟨z, -, rfl⟩
    exact disjoint_left.1 hK (κ.map_target (hmem z)) hb
  · exact congrArg (Ξ · p) (one_mul _)

/-- **Slides along the boundary.**  Two points of a connected piece of the boundary which avoids a
closed set are exchanged by a slide fixing the set. -/
theorem exists_isSlide_of_isPreconnected (hK : IsClosed K) {J : Set F} (hJ : IsPreconnected J)
    (hJb : J ⊆ (𝓡∂ 2).boundary F) (hJK : Disjoint J K) {x y : F} (hx : x ∈ J) (hy : y ∈ J) :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, IsSlide K φ ∧ φ x = y := by
  refine hJ.induction₂' (fun a b => ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, IsSlide K φ ∧ φ a = b)
    (fun a ha => ?_) (fun a b c _ _ _ ⟨φ, hφ, hab⟩ ⟨ψ, hψ, hbc⟩ =>
      ⟨φ.trans ψ, hφ.trans hψ, (congrArg ψ hab).trans hbc⟩) hx hy
  obtain ⟨κ, hκ, hκt, hκs, hκ0⟩ := exists_isSmoothChart_target_eq_univ (hJb ha) hK.isOpen_compl
    (disjoint_left.1 hJK ha)
  have hd : Disjoint κ.source K := disjoint_left.2 fun z hz => (hκs hz).2
  have h00 : κ.symm (halfPoint 0 0) ∈ κ.source := κ.map_target (hκt.ge (mem_univ _))
  have hU : κ.source ∩ κ ⁻¹' {z | |z.1 1| < 2} ∈ 𝓝 a := by
    refine (κ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
      (hκ0 ▸ ⟨h00, ?_⟩)
    rw [mem_preimage, κ.right_inv (hκt.ge (mem_univ _))]
    simp [halfPoint_val_one]
  filter_upwards [inter_mem_nhdsWithin J hU] with b hb
  have hbe := symm_halfPoint_of_mem_boundary hb.2.1 (hJb hb.1)
  have h0 : |(0 : ℝ)| ≤ 2 := by norm_num
  rw [← hκ0, ← hbe]
  exact ⟨exists_isSlide_of_chart hκ hκt hd h0 hb.2.2.le,
    exists_isSlide_of_chart hκ hκt hd hb.2.2.le h0⟩

end MixedLemmas.Skein
