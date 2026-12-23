import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Slab
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Straighten
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Squeezing from pointwise witnesses

Witnesses of a monotone slab that are tangent to the sheet on its boundary and on one end level
go together to one field with this property near these points; so the sheet can be squeezed towards
the other end.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_squeezeField`
* `Canon.Sutured.Piece.IsSheet.exists_squeezed`
* `Canon.Sutured.Piece.IsSheet.exists_squeezed_down`
-/

noncomputable section

open Set Filter Topology Function Bundle
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ}
  {z : N → ℝ} {σ a b c : ℝ}

/-- A field of the slab that is tangent to the sheet near the given witnesses. -/
theorem IsSheet.exists_squeezeField (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hzreg : ∀ x ∈ P.side, z x ∈ Icc a b → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x ≠ 0)
    (hslab : IsMonotoneSlab z P.height σ a b)
    (hw : ∀ x ∈ P.sheet φ, z x ∈ Icc a b → P.height x = 0 ∨ z x = c →
      ∃ w : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) z x w = 1 ∧
        mvfderiv (𝓡 3) (fun p => (φ p).im) x w = 0 ∧
          (P.height x = 0 → 0 < σ * mvfderiv (𝓡 3) P.height x w)) :
    ∃ (v : (x : N) → TangentSpace (𝓡 3) x) (O : Set N),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) N)) ∧ IsOpen O ∧
      (∀ x ∈ P.side, z x ∈ Icc a b → mvfderiv (𝓡 3) z x (v x) = 1) ∧
      (∀ x ∈ P.edge, z x ∈ Icc a b → 0 < σ * mvfderiv (𝓡 3) P.height x (v x)) ∧
      (∀ x ∈ O, mvfderiv (𝓡 3) (fun p => (φ p).im) x (v x) = 0) ∧
      ∀ x ∈ P.sheet φ, z x ∈ Icc a b → P.height x = 0 ∨ z x = c → x ∈ O := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hh := P.isCompactSide.contMDiff
  have hq := hφ.contMDiff_im
  set q := fun p => (φ p).im
  set R := P.side ∩ φ ⁻¹' {1} ∩ z ⁻¹' Icc a b ∩ (P.height ⁻¹' {0} ∪ z ⁻¹' {c})
  have hR : IsCompact R := ((P.isCompact_side.inter_right
    (isClosed_singleton.preimage hφ.contMDiff.continuous)).inter_right
      (isClosed_Icc.preimage hz.continuous)).inter_right
        ((isClosed_singleton.preimage P.continuous_height).union
          (isClosed_singleton.preimage hz.continuous))
  -- about each witness a local field tangent to the sheet
  have hloc : ∀ x ∈ R, ∃ (U : Set N) (Y : (y : N) → TangentSpace (𝓡 3) y), IsOpen U ∧ x ∈ U ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) U ∧
      ∀ y ∈ U, mvfderiv (𝓡 3) z y (Y y) = 1 ∧ mvfderiv (𝓡 3) q y (Y y) = 0 ∧
        (P.height y = 0 → 0 < σ * mvfderiv (𝓡 3) P.height y (Y y)) := by
    rintro x ⟨⟨⟨hxs, hx1⟩, hxz⟩, hx⟩
    obtain ⟨w, hwz, hwq, hwh⟩ := hw x ⟨hxs, hx1⟩ hxz hx
    obtain ⟨p, hp⟩ : ∃ p, mvfderiv (𝓡 3) q x p ≠ 0 := by
      by_contra! hall
      exact hφ.regular x hxs hx1 (ContinuousLinearMap.ext hall)
    have hG := hz.prodMk_space hq
    have hd : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) z y ∧ MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q y :=
      fun y => ⟨(hz y).mdifferentiableAt (by simp), (hq y).mdifferentiableAt (by simp)⟩
    have hsur : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (z y, q y)) x) := by
      rintro ⟨s, t⟩
      refine ⟨(s - t / mvfderiv (𝓡 3) q x p * mvfderiv (𝓡 3) z x p) • w +
        (t / mvfderiv (𝓡 3) q x p) • p,
        (mfderiv_pair_apply (hd x).1 (hd x).2 _).trans (Prod.ext ?_ ?_)⟩
      · change mvfderiv (𝓡 3) z x _ = s
        simp [hwz]
      · change mvfderiv (𝓡 3) q x _ = t
        simp [hwq, div_mul_cancel₀ _ hp]
    have hsplit : ∀ (y : N) (v : TangentSpace (𝓡 3) y),
        mvfderiv (𝓡 3) (fun p => (z p, q p)) y v = ((1 : ℝ), (0 : ℝ)) →
          mvfderiv (𝓡 3) z y v = 1 ∧ mvfderiv (𝓡 3) q y v = 0 := fun y v h =>
      have h' := (mfderiv_pair_apply (hd y).1 (hd y).2 v).symm.trans h
      ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
    by_cases h0 : P.height x = 0
    · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_pos (σ := σ)
        (v := ((1 : ℝ), (0 : ℝ))) isOpen_univ hG.contMDiffOn hh.contMDiffOn (mem_univ x) hsur
        ((mfderiv_pair_apply (hd x).1 (hd x).2 w).trans (Prod.ext hwz hwq)) (hwh h0)
      exact ⟨U, Y, hU, hxU, hY, fun y hy => ⟨(hsplit y _ (hYv y hy).1).1,
        (hsplit y _ (hYv y hy).1).2, fun _ => (hYv y hy).2⟩⟩
    · obtain ⟨U, Y, hU, hxU, hUW, hY, hYv⟩ := exists_local_field_mfderiv_eq
        (isOpen_compl_singleton.preimage P.continuous_height) hG.contMDiffOn h0 hsur
        ((1 : ℝ), (0 : ℝ))
      exact ⟨U, Y, hU, hxU, hY, fun y hy => ⟨(hsplit y _ (hYv y hy)).1,
        (hsplit y _ (hYv y hy)).2, fun h => absurd h (hUW hy)⟩⟩
  choose! U Y hU hxU hY hYv using hloc
  obtain ⟨C, hC, hRC, hCU⟩ := exists_compact_between hR (isOpen_biUnion hU)
    fun x hx => mem_iUnion₂.2 ⟨x, hx, hxU x hx⟩
  -- one field
  let t : (x : N) → Set (TangentSpace (𝓡 3) x) := fun x => {V |
    (x ∈ P.side → z x ∈ Icc a b → mvfderiv (𝓡 3) z x V = 1) ∧
    (P.height x = 0 → z x ∈ Icc a b → 0 < σ * mvfderiv (𝓡 3) P.height x V) ∧
    (x ∈ C → mvfderiv (𝓡 3) q x V = 0)}
  have ht : ∀ x, Convex ℝ (t x) := fun x V hV W hW p r hp hr hpr => by
    refine ⟨fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩
    · rw [map_add, map_smul, map_smul, hV.1 h h', hW.1 h h', smul_eq_mul, smul_eq_mul, mul_one,
        mul_one, hpr]
    · exact (convex_halfSpace_gt ((σ • mvfderiv (𝓡 3) P.height x).isLinear) 0)
        (hV.2.1 h h') (hW.2.1 h h') hp hr hpr
    · rw [map_add, map_smul, map_smul, hV.2.2 h, hW.2.2 h, smul_zero, smul_zero, add_zero]
  obtain ⟨v, hv⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := (⊤ : ℕ∞))
    (TangentSpace (𝓡 3) : N → Type _) t ht fun x => by
    by_cases hxC : x ∈ C
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hCU hxC)
      exact ⟨U i, (hU i hi).mem_nhds hxi, Y i, hY i hi, fun y hy => ⟨fun _ _ => (hYv i hi y hy).1,
        fun h _ => (hYv i hi y hy).2.2 h, fun _ => (hYv i hi y hy).2.1⟩⟩
    have hCc := hC.isClosed.isOpen_compl
    by_cases hx : x ∈ P.side ∧ z x ∈ Icc a b
    swap
    · have hopen : IsOpen ((P.side ∩ z ⁻¹' Icc a b)ᶜ ∩ Cᶜ) :=
        ((P.isCompact_side.isClosed.inter (isClosed_Icc.preimage hz.continuous)).isOpen_compl.inter
          hCc)
      exact ⟨_, hopen.mem_nhds ⟨hx, hxC⟩, fun _ => 0, (Bundle.contMDiff_zeroSection (n := ∞)
        (IB := 𝓡 3) (F := EuclideanSpace ℝ (Fin 3)) ℝ
          (TangentSpace (𝓡 3) : N → Type _)).contMDiffOn,
        fun y hy => ⟨fun h h' => absurd ⟨h, h'⟩ hy.1,
          fun h h' => absurd ⟨(le_of_eq h.symm : (0 : ℝ) ≤ P.height y), h'⟩ hy.1,
          fun h => absurd h hy.2⟩⟩
    have hzx : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x ≠ 0 := hzreg x hx.1 hx.2
    by_cases h0 : P.height x = 0
    · obtain ⟨w, hwz, hwh⟩ := hslab x h0 hx.2
      obtain ⟨V, W, hV, hxV, hVC, hW, hWv⟩ := exists_local_field_pos (v := (1 : ℝ)) hCc
        hz.contMDiffOn hh.contMDiffOn hxC
        (fun s : ℝ => ⟨s • w,
          (map_smul (mvfderiv (𝓡 3) z x) s w).trans (by rw [hwz, smul_eq_mul, mul_one])⟩)
        hwz hwh
      exact ⟨V, hV.mem_nhds hxV, W, hW, fun y hy =>
        ⟨fun _ _ => (hWv y hy).1, fun _ _ => (hWv y hy).2, fun h => absurd h (hVC hy)⟩⟩
    · obtain ⟨V, W, hV, hxV, hVC, hW, hWv⟩ := exists_local_field_mfderiv_eq_one
        (hCc.inter (isOpen_compl_singleton.preimage P.continuous_height)) hz.contMDiffOn
        ⟨hxC, h0⟩ hzx
      exact ⟨V, hV.mem_nhds hxV, W, hW, fun y hy =>
        ⟨fun _ _ => hWv y hy, fun h _ => absurd h (hVC hy).2, fun h => absurd h (hVC hy).1⟩⟩
  exact ⟨fun x => v x, interior C, v.contMDiff, isOpen_interior, fun x => (hv x).1,
    fun x => (hv x).2.1, fun x hx => (hv x).2.2 (interior_subset hx),
    fun x hx hxz h => hRC ⟨⟨hx, hxz⟩, h⟩⟩

/-- The squeeze from pointwise witnesses on the rim and on the bottom level. -/
theorem IsSheet.exists_squeezed (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hσ : 0 < σ) (hzreg : ∀ x ∈ P.side, z x ∈ Icc a b → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x ≠ 0)
    (hslab : IsMonotoneSlab z P.height σ a b)
    (hw : ∀ x ∈ P.sheet φ, z x ∈ Icc a b → P.height x = 0 ∨ z x = a →
      ∃ w : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) z x w = 1 ∧
        mvfderiv (𝓡 3) (fun p => (φ p).im) x w = 0 ∧
          (P.height x = 0 → 0 < σ * mvfderiv (𝓡 3) P.height x w))
    {η : ℝ} (hη : 0 < η) :
    ∃ (Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (T : ℝ) (U : Set N), 0 ≤ T ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      IsOpen U ∧ {x | P.height x ≤ 0 ∨ z x ∉ Ioo a b} ⊆ U ∧ (∀ t, ∀ x ∈ U, Φ t x = x) ∧
      (∀ t, 0 ≤ t → ∀ x, z x ≤ z (Φ t x)) ∧ (∀ t, P.IsSheet (φ ∘ (Φ t).symm)) ∧
      ∀ x ∈ P.sheet (φ ∘ (Φ T).symm), z x ∈ Icc a (b - η) → ∃ w, mvfderiv (𝓡 3) z x w = 1 ∧
        mvfderiv (𝓡 3) (fun p => ((φ ∘ (Φ T).symm) p).im) x w = 0 ∧
          (P.height x = 0 → 0 < σ * mvfderiv (𝓡 3) P.height x w) := by
  obtain ⟨v, O, hv, hO, hvz, hvh, hOv, hOs⟩ := hφ.exists_squeezeField hz hzreg hslab hw
  exact hφ.exists_squeeze hz hv hσ hη hvz hvh hO hOv hOs

/-- The squeeze from pointwise witnesses on the rim and on the top level. -/
theorem IsSheet.exists_squeezed_down (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hσ : σ < 0) (hzreg : ∀ x ∈ P.side, z x ∈ Icc a b → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x ≠ 0)
    (hslab : IsMonotoneSlab z P.height σ a b)
    (hw : ∀ x ∈ P.sheet φ, z x ∈ Icc a b → P.height x = 0 ∨ z x = b →
      ∃ w : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) z x w = 1 ∧
        mvfderiv (𝓡 3) (fun p => (φ p).im) x w = 0 ∧
          (P.height x = 0 → 0 < σ * mvfderiv (𝓡 3) P.height x w))
    {η : ℝ} (hη : 0 < η) :
    ∃ (Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (T : ℝ) (U : Set N), 0 ≤ T ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      IsOpen U ∧ {x | P.height x ≤ 0 ∨ z x ∉ Ioo a b} ⊆ U ∧ (∀ t, ∀ x ∈ U, Φ t x = x) ∧
      (∀ t, 0 ≤ t → ∀ x, z (Φ t x) ≤ z x) ∧ (∀ t, P.IsSheet (φ ∘ (Φ t).symm)) ∧
      ∀ x ∈ P.sheet (φ ∘ (Φ T).symm), z x ∈ Icc (a + η) b → ∃ w, mvfderiv (𝓡 3) z x w = 1 ∧
        mvfderiv (𝓡 3) (fun p => ((φ ∘ (Φ T).symm) p).im) x w = 0 ∧
          (P.height x = 0 → 0 < σ * mvfderiv (𝓡 3) P.height x w) := by
  obtain ⟨v, O, hv, hO, hvz, hvh, hOv, hOs⟩ := hφ.exists_squeezeField hz hzreg hslab hw
  exact hφ.exists_squeeze_down hz hv hσ hη hvz hvh hO hOv hOs

end Canon.Sutured.Piece

end
