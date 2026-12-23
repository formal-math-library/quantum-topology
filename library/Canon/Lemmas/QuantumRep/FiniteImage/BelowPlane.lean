/-
Threading a polynomial along a band of Euclidean 3-space which lies below all the others.
-/
import Canon.Lemmas.QuantumRep.FiniteImage.LowerHalfSpace
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators

/-!
# Threading along a band below a plane

Let `b` be a family of bands of `ℝ³` one of which, the band `i₀`, lies below a horizontal plane
`z = c` while all the others lie above it.  The map `Skein.KauffmanSphere.lowerMap c` sends `ℝ³`
diffeomorphically onto the open half-space below the plane and preserves the orientation, so the
band `i₀` is the image of a band of `ℝ³` and the bands above the plane are spectators
(`Skein.KCF.exists_linearMap_thread_append`): the threading along `b` is the image, under a
linear map of the skein module of `ℝ³` which depends only on the spectators and their
polynomials, of the threading along one band of `ℝ³` of the polynomial of the band `i₀`.  Hence a
polynomial whose threading along every single band of `ℝ³` vanishes can be threaded along the
band `i₀` only to give zero.

## Main results

* `Skein.KauffmanSphere.exists_isBandFamily_lowerMap_eq`: a band below the plane `z = c` is the
  image of a band under `lowerMap c`.
* `Skein.KauffmanSphere.thread_update_eq_zero_of_lt`: the vanishing of the threading.
-/

open scoped Manifold ContDiff
open Set Polynomial Function

noncomputable section

namespace Skein

namespace KauffmanSphere

/-! ### A band below a plane is the image of a band -/

/-- A band of `ℝ³` below the plane `z = c` stays at a positive distance below it. -/
theorem exists_pos_forall_lt_sub {b₀ : ℝ × ℝ → E3}
    (hb₀ : IsBandFamily 𝓘(ℝ, E3) fun _ : Fin 1 => b₀) {c : ℝ}
    (hlo : ∀ s t, |t| ≤ 1 → b₀ (s, t) 2 < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ s t, |t| ≤ 1 → b₀ (s, t) 2 < c - η := by
  have hcont : Continuous fun p : ℝ × ℝ => b₀ p 2 :=
    (contDiff_euclidean.1 (contMDiff_iff_contDiff.1 (hb₀.1 0)) 2).continuous
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, by norm_num, zero_le_one⟩
  obtain ⟨p₀, hp₀, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  have hp₀c : b₀ p₀ 2 < c := hlo p₀.1 p₀.2 (abs_le.2 hp₀.2)
  refine ⟨(c - b₀ p₀ 2) / 2, half_pos (sub_pos.2 hp₀c), fun s t ht => ?_⟩
  have hper : Function.Periodic (fun s' : ℝ => b₀ (s', t)) 1 := fun s' => hb₀.2.1 0 s' t
  obtain ⟨s₀, hs₀, hs₀e⟩ := hper.exists_mem_Ico₀ zero_lt_one s
  have h1 : b₀ (s, t) = b₀ (s₀, t) := hs₀e
  have h2 : b₀ (s₀, t) 2 ≤ b₀ p₀ 2 := hmax ⟨⟨hs₀.1, hs₀.2.le⟩, abs_le.1 ht⟩
  rw [h1]
  linarith

/-- **A band below a plane.**  A band of `ℝ³` which lies below the plane `z = c` is, on its
strip `ℝ × [-1, 1]`, the image of a band of `ℝ³` under the map `lowerMap c` of `ℝ³` onto the
open half-space below the plane. -/
theorem exists_isBandFamily_lowerMap_eq {b₀ : ℝ × ℝ → E3}
    (hb₀ : IsBandFamily 𝓘(ℝ, E3) fun _ : Fin 1 => b₀) {c : ℝ}
    (hlo : ∀ s t, |t| ≤ 1 → b₀ (s, t) 2 < c) :
    ∃ a : ℝ × ℝ → E3, IsBandFamily 𝓘(ℝ, E3) (fun _ : Fin 1 => a) ∧
      ∀ s t, |t| ≤ 1 → lowerMap c (a (s, t)) = b₀ (s, t) := by
  obtain ⟨η, hη, hroom⟩ := exists_pos_forall_lt_sub hb₀ hlo
  have hmem : ∀ x ∈ bandSet (fun _ : Fin 1 => b₀), x 2 < c - η := by
    rintro _ ⟨-, s, t, ht, rfl⟩
    exact hroom s t ht
  refine ⟨fun p => lowerInv c η (b₀ p),
    hb₀.comp_of_injOn (contDiff_lowerInv c hη).contMDiff (fun x hx y hy h => ?_) (fun x hx => ?_)
      (fun _ _ => BoundarylessManifold.isInteriorPoint),
    fun s t ht => lowerMap_lowerInv c hη (hroom s t ht).le⟩
  · rw [← lowerMap_lowerInv c hη (hmem x hx).le, ← lowerMap_lowerInv c hη (hmem y hy).le, h]
  · rw [mfderiv_eq_fderiv]
    exact injective_fderiv_lowerInv c hη (hmem x hx)

/-! ### Threading along a band below all the others -/

/-- An index of `Fin n` is the first one of a numbering of `Fin n` by `Fin (1 + m)`. -/
theorem exists_equiv_castAdd_zero {n : ℕ} (i₀ : Fin n) :
    ∃ (m : ℕ) (e : Fin (1 + m) ≃ Fin n), e (Fin.castAdd m 0) = i₀ := by
  classical
  have hf : Injective ![i₀] := fun x y _ => Subsingleton.elim x y
  let e₁ : Fin 1 ≃ ↥(range ![i₀]) := Equiv.ofInjective _ hf
  let e₂ : Fin (Fintype.card ↥(range ![i₀])ᶜ) ≃ ↥(range ![i₀])ᶜ := (Fintype.equivFin _).symm
  refine ⟨Fintype.card ↥(range ![i₀])ᶜ,
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl _)), ?_⟩
  simp [e₁]

variable {R : Type*} [CommRing R]

/-- **Threading along a band below all the others.**  Let `b` be a family of bands of `ℝ³` whose
band `i₀` lies below a horizontal plane and whose other bands lie above it, and let `P₀` be a
polynomial whose threading along every single band of `ℝ³` vanishes.  Then the threading along
`b` with the polynomial `P₀` on the band `i₀` vanishes, whatever the polynomials on the other
bands: the threading is the image of the threading of `P₀` along one band of `ℝ³` under the
linear map of the spectators, the bands above the plane. -/
theorem thread_update_eq_zero_of_lt {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) (i₀ : Fin n) {c : ℝ}
    (hlo : ∀ s t, |t| ≤ 1 → b i₀ (s, t) 2 < c)
    (hhi : ∀ j, j ≠ i₀ → ∀ s t, |t| ≤ 1 → c < b j (s, t) 2) (A : Rˣ) {P₀ : R[X]}
    (hP₀ : ∀ a : ℝ × ℝ → E3, IsBandFamily 𝓘(ℝ, E3) (fun _ : Fin 1 => a) →
      threadFamily (Manifold.Orientation.euclidean 3) A (fun _ : Fin 1 => P₀) (fun _ => a) = 0)
    (Q : Fin n → R[X]) :
    threadFamily (Manifold.Orientation.euclidean 3) A (update Q i₀ P₀) b = 0 := by
  obtain ⟨m, e, he⟩ := exists_equiv_castAdd_zero i₀
  have hspec : ∀ l : Fin m, e (Fin.natAdd 1 l) ≠ i₀ := fun l => by
    rw [← he]
    intro h
    have := congrArg Fin.val (e.injective h)
    simp at this
  have hσ : Injective fun l : Fin m => e (Fin.natAdd 1 l) := fun l l' h =>
    Fin.natAdd_injective _ _ (e.injective h)
  have hc : IsBandFamily 𝓘(ℝ, E3) fun l : Fin m => b (e (Fin.natAdd 1 l)) := hb.reindex hσ
  have hb₀ : IsBandFamily 𝓘(ℝ, E3) fun _ : Fin 1 => b i₀ :=
    hb.reindex (σ := fun _ : Fin 1 => i₀) fun x y _ => Subsingleton.elim x y
  obtain ⟨a, ha, haj⟩ := exists_isBandFamily_lowerMap_eq hb₀ hlo
  have hdisj : Disjoint (range (lowerMap c)) (bandSet fun l : Fin m => b (e (Fin.natAdd 1 l))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨l, s, t, ht, h⟩
    have h1 : c < lowerMap c x 2 := by
      rw [← h]
      exact hhi _ (hspec l) s t ht
    exact lt_irrefl c (h1.trans (lowerMap_apply_two_lt c x))
  obtain ⟨Λ, hΛ⟩ := KCF.exists_linearMap_thread_append (R := R) (A := A)
    (contDiff_lowerMap c).contMDiff (lowerMap_injective c) (preserves_lowerMap c) hc hdisj
    fun l => Q (e (Fin.natAdd 1 l))
  have h1 := hΛ 1 (fun _ => a) (fun _ => P₀) ha
  rw [hP₀ a ha, map_zero] at h1
  rw [← KCF.thread_comp_equiv e (update Q i₀ P₀) b]
  refine Eq.trans ?_ h1.symm
  have hP : (fun i => update Q i₀ P₀ (e i)) =
      Fin.append (fun _ : Fin 1 => P₀) fun l : Fin m => Q (e (Fin.natAdd 1 l)) := by
    funext i
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left, Subsingleton.elim i 0, he, update_self]
    | right l =>
      rw [Fin.append_right, update_of_ne (hspec l)]
  rw [hP]
  refine KCF.thread_congr_of_eqOn (fun i s t ht => ?_) _
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Subsingleton.elim i 0, he]
    exact (haj s t ht).symm
  | right l =>
    rw [Fin.append_right]

end KauffmanSphere

end Skein
