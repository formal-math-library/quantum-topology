/-
The turns of one-forms along the way of one turn about a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugDirections
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugFieldCopies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StraightStops
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.FormTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedSides

/-!
# Turns of one-forms along the way

The ends of monopoles read one-forms in coordinates that are turned from the direction of the field
of the way to that of the aligned field. Before and after the copies this is one turn. On the way it
leads over the field of the plug. We show that both turns are smooth, that they carry the directions
into each other, and that they are the same in two handles in which the fields agree.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.isTurnedBy_base`: the turn before and after the
  copies.
* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.isTurnedBy_plug`: the turn on the way.
* `SeibergWitten.HeegaardPlug.AlignedField.IsFlat.exchangeUnit_handle_eq`: the directions in two
  handles.
-/

open HeegaardFloer Manifold Matrix Metric FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion

open private contDiffAt_turnPath from Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTurns
open private exists_formMul_eq from Canon.Lemmas.SeibergWitten.VortexSurface.FormTurns
open private field_handle_eq from Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSides
open private field_eq_zero_of_eq ExactField.inFrame_field_eq_zero_iff IsTurnWay.eq_zero from
  Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugDirections

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Multiplication of one-forms by a smooth field of quaternions is smooth. -/
private theorem contMDiff_formMul {q : Y → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun y => formMul (q y) := by
  obtain ⟨M, hM⟩ := exists_formMul_eq
  exact ((M.contMDiff.comp hq).add contMDiff_const).congr fun y => hM (q y)

/-- Two fields that are nowhere opposite are turned into each other by smooth quaternions. -/
private theorem contMDiff_turnPath {v w : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) (h : ∀ y, 0 < 1 + w y ⬝ᵥ v y) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => turnPath (v y) (w y) 1 := fun y =>
  (contDiffAt_turnPath (h y)).contMDiffAt.comp y (hv.prodMk_space hw y)

end SeibergWitten.VortexSurface

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin thin₀ : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {F₀ : PlugField o ι a b c thin₀ T L} {A : Set M}
  {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

/-- Fields that agree in two handles have the same directions there. -/
private theorem exchangeUnit_handle_congr {i j : Fin g ⊕ Fin g} {v v' : M → Fin 3 → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B)
    (h : v' (N.handle j p) = v (N.handle i p)) :
    N.exchangeUnit v' (N.handle j p) = N.exchangeUnit v (N.handle i p) := by
  simp only [exchangeUnit, zeroCutoff, N.coreFunction_handle hp, h]

/-- **The directions in two handles** of a field, of the field of the plug and of the aligned field
are the same, if the frames and the first field agree there. -/
theorem IsFlat.exchangeUnit_handle_eq (hN : N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper))
    (hF : F₀.form = F.form) (hμ : μ ≠ 0) {i j : Fin g ⊕ Fin g} (hij : i.isLeft = j.isLeft)
    {K K' : ExactField o} {r : ℝ} (h : IsFrameIdentification K.frame K'.frame (N.exchange i j r))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) (hr : p ∈ ball 0 r)
    (hK : K'.field (N.handle j p) = K.field (N.handle i p)) :
    N.exchangeUnit K'.field (N.handle j p) = N.exchangeUnit K.field (N.handle i p) ∧
      N.exchangeUnit (F.inFrame K').field (N.handle j p) =
        N.exchangeUnit (F.inFrame K).field (N.handle i p) ∧
      N.exchangeUnit (N.inFrame K').field (N.handle j p) =
        N.exchangeUnit (N.inFrame K).field (N.handle i p) :=
  ⟨exchangeUnit_handle_congr hp hK,
    exchangeUnit_handle_congr hp (hN.inFrame_field_handle_eq hF hij h hp hr),
    exchangeUnit_handle_congr hp (field_handle_eq N hμ (G := N.inFrame K)
      (G' := N.inFrame K') rfl rfl hij h hp hr)⟩

end SeibergWitten.HeegaardPlug.AlignedField

namespace SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
  {G G₀ G₁ : ExactField o} {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o}
  (h : N.IsTurnWay y x j ζ G G₀ G₁ Θ K K')
include h

/-- **Before and after the copies** the field of the way is nowhere opposite to the aligned
field. -/
theorem one_add_exchangeUnit_pos (h₁ : N.HasBentNecks G₁) (hH : H.core < B)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) {u : ℝ}
    (hu : u = 3 ∨ u = 4) (z : M) : 0 < 1 + N.exchangeUnit (N.inFrame (K (u, 0))).field z ⬝ᵥ
      N.exchangeUnit (K (u, 0)).field z := by
  obtain ⟨k, hk, h2⟩ := h.exists_le_exchangeUnit_plug hH
  have h3 := (h2 u (by obtain rfl | rfl := hu <;> constructor <;> norm_num) z).1
  obtain h4 | h4 := h.exchangeUnit_eq_or h₁ hB hu z
  · rw [h4]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  · rw [← h4]
    exact hk.trans_le h3

/-- **The turn of the one-forms** before and after the copies is smooth. -/
theorem contMDiff_formMul_base (h₁ : N.HasBentNecks G₁) (hB : 1 / 10 < B) (hH : H.core < B)
    (hB' : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) {u : ℝ}
    (hu : u = 3 ∨ u = 4) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun z =>
      formMul (VortexSurface.turnPath (N.exchangeUnit (K (u, 0)).field z)
        (N.exchangeUnit (N.inFrame (K (u, 0))).field z) 1) := by
  obtain ⟨h2, -, h3⟩ := h.isSmoothFunctionFamily_exchangeUnit hH hB
  exact contMDiff_formMul (VortexSurface.contMDiff_turnPath (h2.contMDiff u) (h3.contMDiff u)
    (h.one_add_exchangeUnit_pos h₁ hH hB' hu))

/-- **The turn of the one-forms** on the way is smooth, if it leads over the field of the plug. -/
theorem contMDiff_formMul_plug (hB : 1 / 10 < B) (hH : H.core < B) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 6) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun z =>
      formMul (star (VortexSurface.turnPath (N.exchangeUnit (F.inFrame (K (u, 0))).field z)
        (N.exchangeUnit (N.inFrame (K (u, 0))).field z) 1 * VortexSurface.turnPath
          (N.exchangeUnit (K (u, 0)).field z)
            (N.exchangeUnit (F.inFrame (K (u, 0))).field z) 1)) := by
  obtain ⟨h1, h2, h3⟩ := h.isSmoothFunctionFamily_exchangeUnit hH hB
  obtain ⟨k, hk, h4⟩ := h.exists_le_exchangeUnit_plug hH
  exact contMDiff_formMul (starQuaternionCLM.contMDiff.comp (contDiff_mul.comp_contMDiff
    ((VortexSurface.contMDiff_turnPath (h2.contMDiff u) (h3.contMDiff u) fun z =>
      hk.trans_le (h4 u hu z).2).prodMk_space (VortexSurface.contMDiff_turnPath (h1.contMDiff u)
        (h2.contMDiff u) fun z => hk.trans_le (h4 u hu z).1))))

omit [CompactSpace M] [T2Space M] in
/-- The directions along the way have length one where they are not cut off. -/
private theorem dotProduct_exchangeUnit_eq_one (hH : H.core < B) {z : M} (hz : N.zeroCutoff z = 1)
    (u : ℝ) :
    N.exchangeUnit (K (u, 0)).field z ⬝ᵥ N.exchangeUnit (K (u, 0)).field z = 1 ∧
      N.exchangeUnit (F.inFrame (K (u, 0))).field z ⬝ᵥ
        N.exchangeUnit (F.inFrame (K (u, 0))).field z = 1 ∧
      N.exchangeUnit (N.inFrame (K (u, 0))).field z ⬝ᵥ
        N.exchangeUnit (N.inFrame (K (u, 0))).field z = 1 := by
  have h0 : N.field z ≠ 0 := fun h0 => notMem_tsupport_zeroCutoff (H.core_pos.trans hH) hH h0
    (subset_tsupport _ (by rw [Function.mem_support, hz]; exact one_ne_zero))
  exact ⟨dotProduct_exchangeUnit hz fun h1 => h0 (IsTurnWay.eq_zero h hH u z h1),
    dotProduct_exchangeUnit hz fun h1 => h0 (field_eq_zero_of_eq hH
      (F.eq_of_field_eq_zero z
        ((ExactField.inFrame_field_eq_zero_iff F.toExactField _ z).1 h1))),
    dotProduct_exchangeUnit hz fun h1 => h0
      ((ExactField.inFrame_field_eq_zero_iff N.toExactField _ z).1 h1)⟩

variable {E : ExchangeSide M g} (hE : ∀ {z}, E.sine z ≠ 0 → N.zeroCutoff z = 1)
  {Q : C(M, SpinorPair →L[ℝ] SpinorPair)}
include hE

/-- **Before and after the copies** the one-forms are turned from the direction of the field to that
of the aligned field. -/
theorem isTurnedBy_base (h₁ : N.HasBentNecks G₁) (hB : 1 / 10 < B) (hH : H.core < B)
    (hB' : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) {u : ℝ}
    (hu : u = 3 ∨ u = 4) (hQ : ∀ z, Q z = formMul (VortexSurface.turnPath
      (N.exchangeUnit (K (u, 0)).field z) (N.exchangeUnit (N.inFrame (K (u, 0))).field z) 1)) :
    ExchangeSide.IsTurnedBy { E with v := N.exchangeUnit (K (u, 0)).field }
      (N.exchangeUnit (N.inFrame (K (u, 0))).field) Q fun z => VortexSurface.turnPath
        (N.exchangeUnit (K (u, 0)).field z) (N.exchangeUnit (N.inFrame (K (u, 0))).field z) 1 where
  contMDiff := (h.contMDiff_formMul_base h₁ hB hH hB' hu).congr hQ
  eq := hQ
  mul_imQ hz :=
    have h2 := h.dotProduct_exchangeUnit_eq_one hH (hE hz) u
    turnPath_mul_imQ h2.1 h2.2.2

/-- **On the way** the one-forms are turned from the direction of the aligned field to that of the
field of the plug, and from there to that of the field. -/
theorem isTurnedBy_plug (hB : 1 / 10 < B) (hH : H.core < B) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 6)
    (hQ : ∀ z, Q z = formMul (star (VortexSurface.turnPath
      (N.exchangeUnit (F.inFrame (K (u, 0))).field z)
        (N.exchangeUnit (N.inFrame (K (u, 0))).field z) 1 * VortexSurface.turnPath
          (N.exchangeUnit (K (u, 0)).field z)
            (N.exchangeUnit (F.inFrame (K (u, 0))).field z) 1))) :
    ExchangeSide.IsTurnedBy { E with v := N.exchangeUnit (N.inFrame (K (u, 0))).field }
      (N.exchangeUnit (K (u, 0)).field) Q fun z => star (VortexSurface.turnPath
        (N.exchangeUnit (F.inFrame (K (u, 0))).field z)
          (N.exchangeUnit (N.inFrame (K (u, 0))).field z) 1 * VortexSurface.turnPath
            (N.exchangeUnit (K (u, 0)).field z)
              (N.exchangeUnit (F.inFrame (K (u, 0))).field z) 1) where
  contMDiff := (h.contMDiff_formMul_plug hB hH hu).congr hQ
  eq := hQ
  mul_imQ {z} hz := by
    obtain ⟨h1, h2, h3⟩ := h.dotProduct_exchangeUnit_eq_one hH (hE hz) u
    have h4 (v : Fin 3 → ℝ) : star (imQ v) = -imQ v := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    have h5 {p : ℍ[ℝ]} {v w : Fin 3 → ℝ} (h : p * imQ v = imQ w * p) :
        star p * imQ w = imQ v * star p := by
      have h6 := congrArg star h
      rw [star_mul, star_mul, h4, h4, neg_mul, mul_neg, neg_inj] at h6
      exact h6.symm
    refine h5 ?_
    rw [mul_assoc, turnPath_mul_imQ h1 h2, ← mul_assoc, turnPath_mul_imQ h2 h3, mul_assoc]

end SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay
