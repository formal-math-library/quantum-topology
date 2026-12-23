/-
The Hamiltonian vector field of a symplectic submanifold.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.FurtherNotions.OverLink.Approximation
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Evolution
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.RegularFibre
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The Hamiltonian vector field of a symplectic submanifold

If a smooth bilinear form is nondegenerate on the tangent spaces of a submanifold, then a smooth
time-dependent function on the submanifold has a Hamiltonian vector field, which is tangent to the
submanifold and extends smoothly to a neighbourhood.  The function itself extends to the whole space
near a compact set.

## Main results

* `EmbeddedKahler.exists_contDiff_eventuallyEq`: the extension of functions.
* `EmbeddedKahler.exists_hamiltonianField_of_form`: the field for any bilinear form.
* `EmbeddedKahler.exists_hamiltonianField`: the field for the form of a Hermitian space.
-/

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedKahler

/-- A smooth map on an open set at all times becomes smooth everywhere when it is multiplied by a
function of the place with support inside the open set. -/
theorem contDiff_smul_snd {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Set V} (hW : IsOpen W) {χ : V → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχW : tsupport χ ⊆ W) {X : ℝ × V → F}
    (hX : ContDiffOn ℝ ∞ X (univ ×ˢ W)) : ContDiff ℝ ∞ fun p : ℝ × V => χ p.2 • X p := by
  have hs : tsupport (fun p : ℝ × V => χ p.2) ⊆ univ ×ˢ W := fun p hp => ⟨trivial, hχW
    (closure_minimal (t := Prod.snd ⁻¹' tsupport χ) (fun q hq => subset_tsupport χ hq)
      ((isClosed_tsupport χ).preimage continuous_snd) hp)⟩
  exact SeidelSmith.contDiff_smul_of_tsupport_subset (isOpen_univ.prod hW) (hχ.comp contDiff_snd) hs
    hX

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Y : Set E} {H : ℝ → E → ℝ}

section Submanifold

variable [FiniteDimensional ℝ E] {d : ℕ} (hY : HigherBord.IsSubmanifold d Y)
include hY

/-- Smooth maps near the points of a submanifold, with values on it in convex sets, are put together
to one near the submanifold. -/
theorem exists_contDiffOn_forall_mem_convex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ × E → Set F} (ht : ∀ p, p.2 ∈ Y → Convex ℝ (t p))
    (h : ∀ y ∈ Y, ∃ (U : Set E) (X : ℝ × E → F), IsOpen U ∧ y ∈ U ∧ ContDiffOn ℝ ∞ X (univ ×ˢ U) ∧
      ∀ s, ∀ z ∈ Y ∩ U, X (s, z) ∈ t (s, z)) :
    ∃ (W : Set E) (X : ℝ × E → F), IsOpen W ∧ Y ⊆ W ∧ ContDiffOn ℝ ∞ X (univ ×ˢ W) ∧
      ∀ s, ∀ y ∈ Y, X (s, y) ∈ t (s, y) := by
  classical
  have hW := (FurtherNotions.isLocallyClosed_of_isSubmanifold hY).isOpen_coborder
  let W : TopologicalSpace.Opens (ℝ × E) := ⟨univ ×ˢ coborder Y, isOpen_univ.prod hW⟩
  have := FiniteDimensional.proper_real (ℝ × E)
  have := W.2.locallyCompactSpace
  have ht' : ∀ p : W, Convex ℝ {v | p.1.2 ∈ Y → v ∈ t p} := fun p v hv v' hv' a b ha hb hab hp =>
    ht p.1 hp (hv hp) (hv' hp) ha hb hab
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℝ × E) (n := ⊤) ht'
    fun p => by
      by_cases hp : p.1.2 ∈ Y
      · obtain ⟨U, X, hU, hpU, hX, hXt⟩ := h _ hp
        have hU' : IsOpen (univ ×ˢ U : Set (ℝ × E)) := isOpen_univ.prod hU
        exact ⟨Subtype.val ⁻¹' (univ ×ˢ U), (hU'.preimage continuous_subtype_val).mem_nhds
          ⟨trivial, hpU⟩, fun q => X q.1, hX.contMDiffOn.comp contMDiff_subtype_val.contMDiffOn
            fun q hq => hq, fun q hq hqY => hXt q.1.1 q.1.2 ⟨hqY, hq.2⟩⟩
      · have hU : IsOpen {q : W | q.1.2 ∉ Y} := (isClosed_preimage_val_coborder.preimage
          (f := fun q : W => (⟨q.1.2, q.2.2⟩ : coborder Y)) (by fun_prop)).isOpen_compl
        exact ⟨_, hU.mem_nhds hp, 0, contMDiffOn_const, fun q hq hqY => (hq hqY).elim⟩
  let X : ℝ × E → F := fun z => if h : z ∈ W then f ⟨z, h⟩ else 0
  have hX : ∀ w : W, X w = f w := fun w => dif_pos w.2
  refine ⟨coborder Y, X, hW, subset_coborder, fun z hz => ?_, fun s y hy => ?_⟩
  · refine (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_subtype_iff (x := (⟨z, hz⟩ : W))).1 ?_)
      ).contDiffWithinAt
    exact f.contMDiff.contMDiffAt.congr_of_eventuallyEq (.of_forall hX)
  · have hw : (s, y) ∈ W := ⟨trivial, subset_coborder hy⟩
    rw [hX ⟨(s, y), hw⟩]
    exact hf ⟨(s, y), hw⟩ hy

/-- **Extension.**  A smooth time-dependent function on a submanifold agrees near a compact subset
with a smooth function on the whole space. -/
theorem exists_contDiff_eventuallyEq (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Y)) {K : Set E}
    (hK : IsCompact K) (hKY : K ⊆ Y) :
    ∃ H' : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry H') ∧ ∀ᶠ y in 𝓝ˢ K, y ∈ Y → ∀ s, H' s y = H s y := by
  obtain ⟨W, k, hW, hYW, hk, hkH⟩ := exists_contDiffOn_forall_mem_convex hY
    (t := fun p => {H p.1 p.2}) (fun _ _ => convex_singleton _) fun y hy => by
      obtain ⟨A, σ, O, T, hO, hT, hyO, hσ, hA, hσT⟩ := HigherBord.exists_flatChart hY hy
      refine ⟨O ∩ A ⁻¹' T, fun p => H p.1 (σ (A p.2)), hO.inter (hT.preimage A.continuous),
        ⟨hyO, (hA _ ⟨hy, hyO⟩).1⟩, ?_, fun s z hz => congrArg (H s) (hA z ⟨hz.1, hz.2.1⟩).2⟩
      exact hH.comp (contDiff_fst.contDiffOn.prodMk (hσ.comp
        (A.contDiff.comp contDiff_snd).contDiffOn fun p hp => hp.2.2)) fun p hp =>
          ⟨trivial, (hσT _ hp.2.2).1.1⟩
  obtain ⟨χ, hχ, -, hχW, hχ1⟩ := SeidelSmith.exists_cutoff hW hK (hKY.trans hYW)
  refine ⟨fun s y => χ y • k (s, y), contDiff_smul_snd hW hχ hχW hk, hχ1.mono fun y hy hyY s => ?_⟩
  simp only [hy, one_smul]
  exact hkH s y hyY

end Submanifold

/-- The field in linear coordinates `A` of a part of the submanifold, with the inverse `σ`. -/
theorem exists_hamiltonianField_of_chart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Ω : E → E →L[ℝ] E →L[ℝ] ℝ} (hΩ : ContDiff ℝ ∞ Ω)
    (hn : ∀ y ∈ Y, ∀ v ∈ tangent Y y, (∀ w ∈ tangent Y y, Ω y v w = 0) → v = 0)
    (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Y)) {A : E →L[ℝ] V} {σ : V → E} {O : Set E}
    {T : Set V} (hO : IsOpen O) (hT : IsOpen T) (hσ : ContDiffOn ℝ ∞ σ T)
    (hA : ∀ y ∈ Y ∩ O, A y ∈ T ∧ σ (A y) = y) (hσT : ∀ u ∈ T, σ u ∈ Y ∩ O ∧ A (σ u) = u) :
    ∃ X : ℝ × E → E, ContDiffOn ℝ ∞ X (univ ×ˢ (O ∩ A ⁻¹' T)) ∧
      ∀ s, ∀ y ∈ Y ∩ O, X (s, y) ∈ tangent Y y ∧
        ∀ w ∈ tangent Y y, Ω y (X (s, y)) w = fderivWithin ℝ (H s) Y y w := by
  set D : V → V →L[ℝ] E := fderiv ℝ σ
  have hσd : ∀ u ∈ T, HasFDerivAt σ (D u) u := fun u hu =>
    ((hσ.contDiffAt (hT.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hDs : ContDiffOn ℝ ∞ D T := hσ.fderiv_of_isOpen hT (by simp)
  -- the derivative of the parametrisation has the tangent spaces as its ranges
  have hAD : ∀ u ∈ T, ∀ a, A (D u a) = a := fun u hu a => by
    have h1 : HasFDerivAt (fun u => A (σ u)) (A.comp (D u)) u := A.hasFDerivAt.comp u (hσd u hu)
    have h2 : HasFDerivAt (fun u => A (σ u)) (ContinuousLinearMap.id ℝ _) u :=
      (hasFDerivAt_id u).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hT.mem_nhds hu) fun z hz => (hσT z hz).2)
    exact congrArg (fun f => f a) (h1.unique h2)
  have hDt : ∀ u ∈ T, ∀ a, D u a ∈ tangent Y (σ u) := fun u hu a => by
    refine Submodule.subset_span ?_
    have h1 := (hσd u hu).hasFDerivWithinAt.mapsTo_tangent_cone (s := T)
      (tangentConeAt_of_mem_nhds (𝕜 := ℝ) (hT.mem_nhds hu) ▸ mem_univ a)
    exact tangentConeAt_mono (image_subset_iff.2 fun z hz => (hσT z hz).1.1) h1
  have hDA : ∀ u ∈ T, ∀ v ∈ tangent Y (σ u), D u (A v) = v := by
    intro u hu v hv
    have h1 : tangent Y (σ u) ≤ LinearMap.ker
        (((D u).comp A - ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      refine Submodule.span_le.2 fun w hw => sub_eq_zero.2 ?_
      have h2 : HasFDerivWithinAt (σ ∘ A) (ContinuousLinearMap.id ℝ E) Y (σ u) :=
        (hasFDerivWithinAt_id _ Y).congr_of_eventuallyEq (by
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hσT u hu).1.2)] with z hz hz'
            using (hA z ⟨hz, hz'⟩).2) (hA _ (hσT u hu).1).2
      have h3 : HasFDerivAt σ (D u) (A (σ u)) := by
        rw [(hσT u hu).2]
        exact hσd u hu
      exact ((h3.comp (σ u) A.hasFDerivAt).hasFDerivWithinAt.unique_on h2) hw
    exact sub_eq_zero.1 (h1 hv)
  -- the form in the coordinates
  let M : V → V →L[ℝ] V →L[ℝ] ℝ := fun u => (Ω (σ u)).bilinearComp (D u) (D u)
  have hM : ∀ u a b, M u a b = Ω (σ u) (D u a) (D u b) := fun u a b => rfl
  have hMs : ContDiffOn ℝ ∞ M T := contDiffOn_clm_apply.2 fun a => contDiffOn_clm_apply.2 fun b =>
    ((hΩ.comp_contDiffOn hσ).clm_apply (hDs.clm_apply contDiffOn_const)).clm_apply
      (hDs.clm_apply contDiffOn_const)
  have hMi : ∀ u ∈ T, (M u).IsInvertible := fun u hu => by
    have hi : Injective (M u) := (injective_iff_map_eq_zero _).2 fun a ha => by
      rw [← hAD u hu a, hn (σ u) (hσT u hu).1.1 (D u a) (hDt u hu a) fun w hw => ?_,
        map_zero]
      rw [← hDA u hu w hw, ← hM, ha, zero_apply]
    have h : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) := by
      rw [← Subspace.dual_finrank_eq (K := ℝ) (V := V)]
      exact LinearEquiv.finrank_eq LinearMap.toContinuousLinearMap
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (M u : V →ₗ[ℝ] V →L[ℝ] ℝ) hi
      h).toContinuousLinearEquiv, rfl⟩
  -- the function in the coordinates
  let h : ℝ × V → ℝ := fun p => H p.1 (σ p.2)
  have hh : ContDiffOn ℝ ∞ h (univ ×ˢ T) := hH.comp (contDiff_fst.contDiffOn.prodMk
    (hσ.comp contDiff_snd.contDiffOn fun p hp => hp.2)) fun p hp => ⟨trivial, (hσT _ hp.2).1.1⟩
  let ℓ : ℝ × V → V →L[ℝ] ℝ := fun p => (fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ ℝ V)
  have hℓ : ContDiffOn ℝ ∞ ℓ (univ ×ˢ T) :=
    (hh.fderiv_of_isOpen (isOpen_univ.prod hT) (by simp)).clm_comp contDiffOn_const
  have hℓ' : ∀ s, ∀ u ∈ T, ∀ b, ℓ (s, u) b = fderivWithin ℝ (H s) Y (σ u) (D u b) := by
    intro s u hu b
    have h1 : HasFDerivAt (fun u => H s (σ u)) (ℓ (s, u)) u :=
      ((hh.contDiffAt ((isOpen_univ.prod hT).mem_nhds ⟨trivial, hu⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp u (hasFDerivAt_prodMk_right s u)
    have h2 : HasFDerivWithinAt (H s) (fderivWithin ℝ (H s) Y (σ u)) Y (σ u) :=
      ((hH.comp (contDiff_prodMk_right s).contDiffOn fun _ hz => ⟨trivial, hz⟩).differentiableOn
        (by simp) _ (hσT u hu).1.1).hasFDerivWithinAt
    exact congrArg (fun f => f b) (h1.unique (h2.comp_hasFDerivAt u (hσd u hu)
      (Filter.eventually_of_mem (hT.mem_nhds hu) fun z hz => (hσT z hz).1.1)))
  -- the field in the coordinates
  let ξ : ℝ × V → V := fun p => (M p.2).inverse (ℓ p)
  have hξ : ContDiffOn ℝ ∞ ξ (univ ×ˢ T) := by
    refine ContDiffOn.clm_apply (fun p hp => ?_) hℓ
    exact ((hMi p.2 hp.2).contDiffAt_map_inverse).comp_contDiffWithinAt p
      (hMs.comp contDiff_snd.contDiffOn (fun p hp => hp.2) p hp)
  have hξ' : ∀ s, ∀ u ∈ T, M u (ξ (s, u)) = ℓ (s, u) := fun s u hu =>
    (hMi u hu).self_apply_inverse _
  have hmaps : MapsTo (fun p : ℝ × E => (p.1, A p.2)) (univ ×ˢ (O ∩ A ⁻¹' T)) (univ ×ˢ T) :=
    fun p hp => ⟨trivial, hp.2.2⟩
  have hAc : ContDiffOn ℝ ∞ (fun p : ℝ × E => (p.1, A p.2)) (univ ×ˢ (O ∩ A ⁻¹' T)) :=
    (contDiff_fst.prodMk (A.contDiff.comp contDiff_snd)).contDiffOn
  refine ⟨fun p => D (A p.2) (ξ (p.1, A p.2)), ?_, fun s y hy => ?_⟩
  · exact ((hDs.comp contDiff_snd.contDiffOn fun p hp => hp.2).comp hAc hmaps).clm_apply
      (hξ.comp hAc hmaps)
  · obtain ⟨hyT, hye⟩ := hA y hy
    have h1 := hDt _ hyT (ξ (s, A y))
    rw [hye] at h1
    refine ⟨h1, fun w hw => ?_⟩
    have h2 : D (A y) (A w) = w := hDA _ hyT w (by rwa [hye])
    have h3 := hℓ' s _ hyT (A w)
    rw [hye, h2, ← hξ' s _ hyT, hM, h2, hye] at h3
    exact h3

/-- **The Hamiltonian vector field.**  For a smooth bilinear form `Ω` that is nondegenerate on the
tangent spaces of a submanifold `Y`, a smooth time-dependent function `H` on `Y` has a vector field
`X` with `Ω(X, ·) = dH`, tangent to `Y`, which extends smoothly to a neighbourhood of `Y`. -/
theorem exists_hamiltonianField_of_form [FiniteDimensional ℝ E] {d : ℕ}
    (hY : HigherBord.IsSubmanifold d Y) {Ω : E → E →L[ℝ] E →L[ℝ] ℝ} (hΩ : ContDiff ℝ ∞ Ω)
    (hn : ∀ y ∈ Y, ∀ v ∈ tangent Y y, (∀ w ∈ tangent Y y, Ω y v w = 0) → v = 0)
    (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Y)) :
    ∃ (W : Set E) (X : ℝ × E → E), IsOpen W ∧ Y ⊆ W ∧ ContDiffOn ℝ ∞ X (univ ×ˢ W) ∧
      ∀ s, ∀ y ∈ Y, X (s, y) ∈ tangent Y y ∧
        ∀ w ∈ tangent Y y, Ω y (X (s, y)) w = fderivWithin ℝ (H s) Y y w := by
  refine exists_contDiffOn_forall_mem_convex hY (t := fun p => {v | v ∈ tangent Y p.2 ∧
    ∀ w ∈ tangent Y p.2, Ω p.2 v w = fderivWithin ℝ (H p.1) Y p.2 w})
    (fun p _ v hv v' hv' a b _ _ hab => ?_) fun y hy => ?_
  · exact ⟨add_mem (Submodule.smul_mem _ a hv.1) (Submodule.smul_mem _ b hv'.1), fun w hw => by
      rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, hv.2 w hw, hv'.2 w hw,
        ← add_smul, hab, one_smul]⟩
  · obtain ⟨A, σ, O, T, hO, hT, hyO, hσ, hA, hσT⟩ := HigherBord.exists_flatChart hY hy
    obtain ⟨X, hX, hXe⟩ := exists_hamiltonianField_of_chart hΩ hn hH hO hT hσ hA hσT
    exact ⟨_, X, hO.inter (hT.preimage A.continuous), ⟨hyO, (hA _ ⟨hy, hyO⟩).1⟩, hX,
      fun s z hz => hXe s z ⟨hz.1, hz.2.1⟩⟩

/-- **The Hamiltonian vector field.**  A smooth time-dependent function `H` on a symplectic
submanifold `Y` has a vector field `X` with `ω(X, ·) = dH`, tangent to `Y`, which extends smoothly
to a neighbourhood of `Y`. -/
theorem exists_hamiltonianField (hY : IsSymplecticSubmanifold Y)
    (hH : ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ Y)) :
    ∃ (W : Set E) (X : ℝ × E → E), IsOpen W ∧ Y ⊆ W ∧ ContDiffOn ℝ ∞ X (univ ×ˢ W) ∧
      ∀ s, ∀ y ∈ Y, X (s, y) ∈ tangent Y y ∧
        ∀ w ∈ tangent Y y, symplecticForm (X (s, y)) w = fderivWithin ℝ (H s) Y y w := by
  have := hY.finiteDimensional
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨d, hd⟩ := hY.exists_isSubmanifold
  exact exists_hamiltonianField_of_form hd (Ω := fun _ => SeidelSmith.imInner E) contDiff_const
    hY.nondegenerate hH

end EmbeddedKahler
