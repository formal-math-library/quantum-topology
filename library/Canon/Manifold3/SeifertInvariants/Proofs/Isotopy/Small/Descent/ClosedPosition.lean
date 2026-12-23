/-
Position of the dividing circle when the bottom circle misses a given circle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.SideReturn
import Canon.Lemmas.Surface.RelativeGeneralPosition
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Position

/-!
# Position with the bottom circle off a circle

Among the framed pairs whose bottom circle misses a circle `E` one has fewest crossings of the
dividing circle with `E`. Isotopies of the level that keep the bottom circle in its place show
that these crossings are finitely many and transverse, and that no lift of `E` comes back to a
line of the dividing circle between the same two spots: it would cut off a bigon, and the push
across the bigon keeps the bottom circle and lowers the number.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_framed_no_null_return`
-/

open Set Function Topology Metric MarkedSurface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' : Set M}

namespace LevelBlocks

/-- **A position without null returns.** Some framed pair with bottom circle off `E` has a
dividing circle transverse to `E` whose lines no lift of `E` leaves and meets again between the
same spots. -/
theorem exists_framed_no_null_return (X : LevelBlocks o L A A') {D F E : Set M}
    (hE : IsEssentialDiscRel L E) (hDF : X.IsFramed D F) (hoff : Disjoint (D ∩ L) (E ∩ L)) :
    ∃ D₁ F₁, X.IsFramed D₁ F₁ ∧ Disjoint (D₁ ∩ L) (E ∩ L) ∧ (F₁ ∩ E ∩ L).Finite ∧
      Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' F₁) ∧
      ∀ (Φ : LevelFrame L A A' D₁ F₁ X.α X.β) (v : ℂ) (g : ℝ → ℂ), v ≠ 0 → Continuous g →
        (∀ t, g (t + 1) = g t + v) → (∀ t, g t ∉ spots) →
        (∀ s t (m n : ℤ), g t = g s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j) →
        range (Φ.chart ∘ g) = E ∩ L → ∀ (k : ℤ) (s t : ℝ), s < t → (g s).re = k / 2 →
        (g t).re = k / 2 → (∀ u ∈ Ioo s t, |(g u).re - k / 2| ∈ Ioo (0 : ℝ) (1 / 2)) →
        ⌊(g s).im⌋ ≠ ⌊(g t).im⌋ := by
  obtain ⟨⟨D₁, F₁⟩, ⟨hfr, hd⟩, hmin⟩ :=
    (InvImage.wf (fun P : Set M × Set M => (P.2 ∩ E ∩ L).encard) wellFounded_lt).has_min
      {P | X.IsFramed P.1 P.2 ∧ Disjoint (P.1 ∩ L) (E ∩ L)} ⟨(D, F), hDF, hoff⟩
  refine ⟨D₁, F₁, hfr, hd, ?_⟩
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hS := X.hasPlaneCharts
  obtain ⟨eE, heEe, heE⟩ := hE.1.isSimpleClosedCurve_preimage
  have hFess : IsEssentialDiscRel L F₁ := hfr.2.1.1.1
  obtain ⟨eF, heFe, heF⟩ := hFess.1.isSimpleClosedCurve_preimage
  have hDess : IsEssentialDiscRel L D₁ := hfr.1.1.1
  set Y : Set L := Subtype.val ⁻¹' D₁
  have hY : IsClosed Y := hDess.1.isCompact.isClosed.preimage continuous_subtype_val
  have hEY : ∀ x : L, (x : M) ∈ E → x ∉ Y := fun x hxE hxD =>
    disjoint_left.1 hd ⟨hxD, x.2⟩ ⟨hxE, x.2⟩
  have hflatE : ∀ x ∈ (Subtype.val ⁻¹' E : Set L),
      PlanarAt (Subtype.val ⁻¹' E : Set L) x {w | w.im = 0} := fun x hx => heE ▸ (by
    obtain ⟨z, rfl⟩ := heE.ge hx
    exact Surface.planarAt_range_circle hS heEe.continuous heEe.injective z)
  have hflatF : ∀ x ∈ (Subtype.val ⁻¹' F₁ : Set L),
      PlanarAt (Subtype.val ⁻¹' F₁ : Set L) x {w | w.im = 0} := fun x hx => heF ▸ (by
    obtain ⟨z, rfl⟩ := heF.ge hx
    exact Surface.planarAt_range_circle hS heFe.continuous heFe.injective z)
  have himgF :
      Subtype.val '' ((Subtype.val ⁻¹' E : Set L) ∩ Subtype.val ⁻¹' F₁) = F₁ ∩ E ∩ L := by
    rw [← preimage_inter, Subtype.image_preimage_coe, inter_comm, inter_comm E]
  -- an isotopy that keeps the bottom circle does not lower the number
  have hle : ∀ H : I → L ≃ₜ L, Continuous (fun p : I × L => H p.1 p.2) →
      H 0 = Homeomorph.refl L → H 1 '' Y = Y →
      ((Subtype.val ⁻¹' E : Set L) ∩ Subtype.val ⁻¹' F₁).encard ≤
        ((Subtype.val ⁻¹' E : Set L) ∩ H 1 '' (Subtype.val ⁻¹' F₁)).encard := by
    intro H hc h0 hY'
    obtain ⟨k, -, hk, hkL, -, -, hkF⟩ := X.exists_move H hc h0
    have himg : ∀ S : Set M, k '' S ∩ L = Subtype.val '' (H 1 '' (Subtype.val ⁻¹' S)) := by
      intro S
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hxL⟩
        rw [← hkL] at hxL
        exact ⟨_, ⟨⟨y, k.injective.mem_set_image.1 hxL⟩, hy, rfl⟩,
          (hk ⟨y, k.injective.mem_set_image.1 hxL⟩).symm⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨⟨y, hy, hk y⟩, (H 1 y).2⟩
    have hkD : k '' D₁ ∩ L = D₁ ∩ L := by
      rw [himg, hY', Subtype.image_preimage_coe, inter_comm]
    have h : ¬(k '' F₁ ∩ E ∩ L).encard < (F₁ ∩ E ∩ L).encard :=
      hmin (k '' D₁, k '' F₁) ⟨hkF _ _ hfr, hkD.symm ▸ hd⟩
    rw [inter_right_comm, himg, ← image_inter_preimage, ← himgF,
      Subtype.val_injective.injOn.encard_image, Subtype.val_injective.injOn.encard_image,
      not_lt] at h
    rwa [inter_comm (Subtype.val ⁻¹' E : Set L) (H 1 '' _)]
  obtain ⟨Φ₀⟩ := hfr.2.2.1
  have hFY : ((Subtype.val ⁻¹' F₁ : Set L) ∩ Y).Finite := by
    have hfinC : {u : Circle | (u : ℂ).re = 0}.Finite :=
      ((toFinite ({Complex.I, -Complex.I} : Set ℂ)).preimage
        (f := fun u : Circle => (u : ℂ)) Circle.coe_injective.injOn).subset
        fun u hu => by
          have h := Complex.sq_norm (u : ℂ)
          rw [Circle.norm_coe, Complex.normSq_apply, show (u : ℂ).re = 0 from hu] at h
          exact (mul_self_eq_one_iff.1 (show (u : ℂ).im * (u : ℂ).im = 1 by linarith)).imp
            (fun e => Complex.ext (by simpa using hu) (by simp [e]))
            fun e => Complex.ext (by simpa using hu) (by simp [e])
    refine Finite.of_finite_image ((hfinC.image (Φ₀.bank 0)).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨x, ⟨hxF, hxD⟩, rfl⟩
    obtain ⟨u, hu⟩ := (Φ₀.range_bank 0 zero_mem_spots).ge ⟨hxD, x.2⟩
    exact ⟨u, (Φ₀.bank_mem_dividing 0 zero_mem_spots u).1 (hu ▸ hxF), hu⟩
  have hfin : ((Subtype.val ⁻¹' E : Set L) ∩ Subtype.val ⁻¹' F₁).Finite := by
    obtain ⟨H, hc, h0, hfix, hf⟩ := Surface.exists_finite_crossings_fixing hY
      (heE ▸ isCompact_range heEe.continuous) hflatE
      (Surface.isCurveDiagram_of_planarAt (heF ▸ isCompact_range heFe.continuous) hflatF hFY)
      fun x hx hxY => (hEY x hx hxY).elim
    have hY' : H 1 '' Y = Y :=
      (EqOn.image_eq (f₂ := id) fun x hx => hfix x hx).trans (image_id Y)
    exact finite_of_encard_le_coe ((hle H hc h0 hY').trans hf.encard_eq_coe_toFinset_card.le)
  have htr : Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' F₁) :=
    Surface.transverse_of_least_fixing hflatE hflatF hfin hY
      (disjoint_left.2 fun x hx hxY => hEY x hx.1 hxY) fun H hc h0 hfix =>
        hle H hc h0 ((EqOn.image_eq (f₂ := id) fun x hx => hfix x hx).trans (image_id Y))
  refine ⟨himgF ▸ hfin.image _, htr, fun Φ v g hv hg hgv hgoff hsimple hrange k s t hst hs ht hbet
    hfl => ?_⟩
  obtain ⟨d, hdc, hdi, hup, hlo, hin, hrim, hdD⟩ := Φ.exists_bigon_of_sideReturn
    (himgF ▸ hfin.image _) htr hv hg hgv hgoff hsimple hrange ⟨k, s, t, hst, hs, ht, hbet, hfl⟩
  obtain ⟨H, hc, h0, hY', x, hx, hsub⟩ := Surface.exists_fewer_of_bigon_rungs hS
    heFe.continuous heFe.injective heEe.continuous heEe.injective
    (e := eF) (e' := eE) (by rw [heE, heF]; exact htr) hdc hdi
    (by rw [heF]; exact hup) (by rw [heE]; exact hlo) (by rw [heE, heF]; exact hin)
    (by rw [heE, heF]; exact hrim) hY (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun z hz => iff_of_false (hdD z hz) (by simp)) (fun i => i.elim0)
    fun i => i.elim0
  rw [heE, heF, inter_comm] at hsub
  rw [heE, heF, inter_comm] at hx
  rw [inter_comm (Subtype.val ⁻¹' F₁ : Set L)] at hsub
  exact absurd (hle H hc h0 hY') (not_le.2 ((encard_mono hsub).trans_lt
    (hfin.sdiff.encard_lt_encard (sdiff_singleton_ssubset.2 hx))))

end LevelBlocks

end Manifold3.SeifertIsotopy
