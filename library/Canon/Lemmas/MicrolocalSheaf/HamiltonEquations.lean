import Canon.Geometry.Manifold.AlmostComplex.Conical
import Canon.Lemmas.MicrolocalSheaf.IsotopyBasic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Hamilton's equations for homogeneous Hamiltonian isotopies of a normed space

An isotopy of `Ṫ*E` is at each time symplectic for the form `dξ ∧ dx`, and its velocity field is
the Hamiltonian field of its generating function. Conversely a homogeneous symplectic map
preserves the form `ξ dx`.
-/

open Set Bundle Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pairing of the covector part of a family `F` with the base part of its derivative in a
fixed direction, differentiated. -/
theorem hasFDerivAt_pairing {F : ℝ × (E × (E →L[ℝ] ℝ)) → E × (E →L[ℝ] ℝ)}
    {q : ℝ × (E × (E →L[ℝ] ℝ))} (hF : ContDiffAt ℝ ∞ F q) (u : ℝ × (E × (E →L[ℝ] ℝ))) :
    ∃ K : ℝ × (E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ,
      HasFDerivAt (fun w => (F w).2 ((fderiv ℝ F w u).1)) K q ∧
      ∀ a, K a = (fderiv ℝ F q a).2 ((fderiv ℝ F q u).1) +
        (F q).2 ((fderiv ℝ (fderiv ℝ F) q a u).1) := by
  have h1 : HasFDerivAt F (fderiv ℝ F q) q :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) q) q :=
    ((hF.fderiv_right (m := 1)
      (by simpa [one_add_one_eq_two] using ENat.LEInfty.out)).differentiableAt
        (by norm_num)).hasFDerivAt
  have h3 := (h1.snd).clm_apply ((h2.clm_apply (hasFDerivAt_const u q)).fst)
  refine ⟨_, h3, fun a => ?_⟩
  simp [add_comm]

/-- Differentiating the preservation of `ξ dx` in an arbitrary direction. -/
theorem fderiv_liouville {F : ℝ × (E × (E →L[ℝ] ℝ)) → E × (E →L[ℝ] ℝ)}
    {O : Set (ℝ × (E × (E →L[ℝ] ℝ)))} (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O)
    (hL : ∀ q ∈ O, ∀ v : E × (E →L[ℝ] ℝ), (F q).2 ((fderiv ℝ F q (0, v)).1) = q.2.2 v.1)
    {q : ℝ × (E × (E →L[ℝ] ℝ))} (hq : q ∈ O) (a : ℝ × (E × (E →L[ℝ] ℝ)))
    (v : E × (E →L[ℝ] ℝ)) :
    (fderiv ℝ F q a).2 ((fderiv ℝ F q (0, v)).1) +
      (F q).2 ((fderiv ℝ (fderiv ℝ F) q a (0, v)).1) = a.2.2 v.1 := by
  obtain ⟨K, hK, hKa⟩ := hasFDerivAt_pairing (hF.contDiffAt (hO.mem_nhds hq)) (0, v)
  have h : HasFDerivAt (fun w : ℝ × (E × (E →L[ℝ] ℝ)) => w.2.2 v.1)
      ((ContinuousLinearMap.apply ℝ ℝ v.1).comp ((ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × (E →L[ℝ] ℝ))))) q :=
    (((ContinuousLinearMap.apply ℝ ℝ v.1).comp ((ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × (E →L[ℝ] ℝ)))))).hasFDerivAt
  have := hK.unique (h.congr_of_eventuallyEq (eventually_of_mem (hO.mem_nhds hq)
    fun w hw => hL w hw v))
  rw [← hKa a, this]
  rfl

variable {Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) E → Manifold.CotangentBundle 𝓘(ℝ, E) E}
  {J : Set ℝ}

/-- The preservation of `ξ dx` by an isotopy, as an identity for the map on `J × E × E*`. -/
theorem IsHomogeneousHamiltonianIsotopy.pairing_fderiv
    (h : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) J Φ) {q : ℝ × (E × (E →L[ℝ] ℝ))}
    (hq : q ∈ interior J ×ˢ {z : E × (E →L[ℝ] ℝ) | z.2 ≠ 0}) (v : E × (E →L[ℝ] ℝ)) :
    (toPair (Φ q.1 (ofPair q.2))).2
        ((fderiv ℝ (fun w : ℝ × (E × (E →L[ℝ] ℝ)) => toPair (Φ w.1 (ofPair w.2))) q (0, v)).1) =
      q.2.2 v.1 := by
  have hn : interior J ×ˢ {z : E × (E →L[ℝ] ℝ) | z.2 ≠ 0} ∈ 𝓝 q :=
    (isOpen_interior.prod (isOpen_ne_fun continuous_snd continuous_const)).mem_nhds hq
  have hd := ((h.contDiffOn_toPair.mono (prod_mono interior_subset subset_rfl)).contDiffAt
    hn).differentiableAt (by simp) |>.hasFDerivAt
  have hd' : HasFDerivAt (fun w : ℝ × (E × (E →L[ℝ] ℝ)) => toPair (Φ w.1 (ofPair w.2))) _
      ((fun w => (q.1, w)) q.2) := hd
  have hs := (hd'.comp q.2 ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))).fst
  exact (preservesLiouvilleAt_iff_of_hasFDerivAt (p := ofPair q.2) hs).1
    (h.preservesLiouville q.1 (interior_subset hq.1) (ofPair q.2) hq.2) v

/-- At interior times an isotopy preserves the symplectic form `dξ ∧ dx`. -/
theorem IsHomogeneousHamiltonianIsotopy.symplecticForm_fderiv
    (h : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) J Φ) {t : ℝ} (ht : J ∈ 𝓝 t)
    {z : E × (E →L[ℝ] ℝ)} (hz : z.2 ≠ 0) (u v : E × (E →L[ℝ] ℝ)) :
    CotangentSpace.symplecticForm (fderiv ℝ (fun w => toPair (Φ t (ofPair w))) z u)
      (fderiv ℝ (fun w => toPair (Φ t (ofPair w))) z v) = CotangentSpace.symplecticForm u v := by
  set F := fun w : ℝ × (E × (E →L[ℝ] ℝ)) => toPair (Φ w.1 (ofPair w.2)) with hFdef
  have hO : IsOpen (interior J ×ˢ {z : E × (E →L[ℝ] ℝ) | z.2 ≠ 0}) :=
    isOpen_interior.prod (isOpen_ne_fun continuous_snd continuous_const)
  have hq : (t, z) ∈ interior J ×ˢ {z : E × (E →L[ℝ] ℝ) | z.2 ≠ 0} :=
    ⟨mem_interior_iff_mem_nhds.2 ht, hz⟩
  have hF : ContDiffOn ℝ ∞ F (interior J ×ˢ {z : E × (E →L[ℝ] ℝ) | z.2 ≠ 0}) :=
    h.contDiffOn_toPair.mono (prod_mono interior_subset subset_rfl)
  have hd := (hF.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp) |>.hasFDerivAt
  have hs : HasFDerivAt (fun w => toPair (Φ t (ofPair w)))
      ((fderiv ℝ F (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ (E × (E →L[ℝ] ℝ)))) z :=
    hd.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  have huv := fderiv_liouville hO hF (fun q hq v => h.pairing_fderiv hq v) hq (0, u) v
  have hvu := fderiv_liouville hO hF (fun q hq v => h.pairing_fderiv hq v) hq (0, v) u
  have hsym := ((hF.contDiffAt (hO.mem_nhds hq)).isSymmSndFDerivAt
    (by simpa using ENat.LEInfty.out)) (0, u) (0, v)
  rw [hsym] at huv
  rw [hs.fderiv]
  simp only [CotangentSpace.symplecticForm, LinearMap.mk₂_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] at *
  linarith

/-- Hamilton's equations: the velocity `γ'` of a trajectory `γ` at an interior time and the
differential `D` of the generating function there satisfy `D (a, b) = b (ẋ) - ξ̇ (a)`. -/
theorem IsHomogeneousHamiltonianIsotopy.hasFDerivAt_generatingHamiltonian
    (h : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) J Φ) {t : ℝ} (ht : J ∈ 𝓝 t)
    {z : E × (E →L[ℝ] ℝ)} (hz : z.2 ≠ 0) :
    ∃ D : E × (E →L[ℝ] ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun w => generatingHamiltonian 𝓘(ℝ, E) Φ t (ofPair w)) D
        (toPair (Φ t (ofPair z))) ∧
      ∀ v : E × (E →L[ℝ] ℝ), D v = v.2 ((deriv (fun s => toPair (Φ s (ofPair z))) t).1) -
        (deriv (fun s => toPair (Φ s (ofPair z))) t).2 v.1 := by
  set F := fun w : ℝ × (E × (E →L[ℝ] ℝ)) => toPair (Φ w.1 (ofPair w.2)) with hFdef
  have hne : IsOpen {z : E × (E →L[ℝ] ℝ) | z.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  have hO : IsOpen (interior J ×ˢ {z : E × (E →L[ℝ] ℝ) | z.2 ≠ 0}) := isOpen_interior.prod hne
  have htJ : t ∈ interior J := mem_interior_iff_mem_nhds.2 ht
  have hF : ContDiffOn ℝ ∞ F (interior J ×ˢ {z : E × (E →L[ℝ] ℝ) | z.2 ≠ 0}) :=
    h.contDiffOn_toPair.mono (prod_mono interior_subset subset_rfl)
  have hq : (t, z) ∈ interior J ×ˢ {z : E × (E →L[ℝ] ℝ) | z.2 ≠ 0} := ⟨htJ, hz⟩
  have hcurve : ∀ y : E × (E →L[ℝ] ℝ), y.2 ≠ 0 →
      HasDerivAt (fun s => F (s, y)) (fderiv ℝ F (t, y) (1, 0)) t := fun y hy =>
    ((hF.contDiffAt (hO.mem_nhds (show (t, y) ∈ _ from Set.mk_mem_prod htJ
      (show y ∈ {z : E × (E →L[ℝ] ℝ) | z.2 ≠ 0} from hy)))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt
      t (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t y))
  obtain ⟨G, hG, hGm, hGF, hFG⟩ := h.exists_contDiffOn_inverse (mem_of_mem_nhds ht)
  set q0 := toPair (Φ t (ofPair z)) with hq0
  have hq0n : q0.2 ≠ 0 := h.mapsTo t (mem_of_mem_nhds ht) (x := ofPair z) hz
  have hGd := ((hG.contDiffAt (hne.mem_nhds hq0n)).differentiableAt (by simp)).hasFDerivAt
  have hGz : G q0 = z := hGF z hz
  obtain ⟨K, hK, hKa⟩ := hasFDerivAt_pairing (hF.contDiffAt (hO.mem_nhds hq)) (1, 0)
  have hm : HasFDerivAt (fun w => (t, G w))
      ((ContinuousLinearMap.inr ℝ ℝ (E × (E →L[ℝ] ℝ))).comp (fderiv ℝ G q0)) q0 :=
    (hasFDerivAt_const t q0).prodMk hGd
  have hid : ∀ v, fderiv ℝ F (t, z) (0, fderiv ℝ G q0 v) = v := by
    intro v
    have hd : HasFDerivAt F (fderiv ℝ F (t, z)) (t, G q0) := by
      rw [hGz]
      exact ((hF.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have := (hd.comp q0 hm).unique ((hasFDerivAt_id q0).congr_of_eventuallyEq
      (eventually_of_mem (hne.mem_nhds hq0n) fun w hw => by exact hFG w hw))
    exact DFunLike.congr_fun this v
  refine ⟨K.comp ((ContinuousLinearMap.inr ℝ ℝ (E × (E →L[ℝ] ℝ))).comp (fderiv ℝ G q0)), ?_,
    fun v => ?_⟩
  · have hK' : HasFDerivAt (fun w => (F w).2 ((fderiv ℝ F w (1, 0)).1)) K (t, G q0) := by
      rw [hGz]; exact hK
    refine (hK'.comp q0 hm).congr_of_eventuallyEq (eventually_of_mem (hne.mem_nhds hq0n)
      fun w hw => ?_)
    have := generatingHamiltonian_eq_of_hasDerivAt (p := ofPair (G w))
      (h.injOn (mem_of_mem_nhds ht)) (hGm w hw) (hcurve _ (hGm w hw)).fst
    conv_lhs => rw [← hFG w hw]
    exact this
  · have hL := fderiv_liouville hO hF (fun q hq v => h.pairing_fderiv hq v) hq (1, 0)
      (fderiv ℝ G q0 v)
    have hsym := ((hF.contDiffAt (hO.mem_nhds hq)).isSymmSndFDerivAt
      (by simpa using ENat.LEInfty.out)) (1, 0) (0, fderiv ℝ G q0 v)
    rw [hid, hsym] at hL
    rw [(hcurve z hz).deriv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hKa, hid]
    simp only [zero_apply, Prod.snd_zero] at hL
    linarith

/-- A homogeneous map of `Ṫ*E` that preserves `dξ ∧ dx` at `p` preserves `ξ dx` at `p`. -/
theorem preservesLiouvilleAt_of_symplecticForm
    {F : Manifold.CotangentBundle 𝓘(ℝ, E) E → Manifold.CotangentBundle 𝓘(ℝ, E) E}
    {p : Manifold.CotangentBundle 𝓘(ℝ, E) E}
    {D : E × (E →L[ℝ] ℝ) →L[ℝ] E × (E →L[ℝ] ℝ)}
    (hD : HasFDerivAt (fun z => toPair (F (ofPair z))) D (toPair p))
    (hhom : ∀ r : ℝ, 0 < r → F ⟨p.proj, r • p.2⟩ = ⟨(F p).proj, r • (F p).2⟩)
    (hω : ∀ u v, CotangentSpace.symplecticForm (D u) (D v) = CotangentSpace.symplecticForm u v) :
    PreservesLiouvilleAt 𝓘(ℝ, E) F p := by
  refine (preservesLiouvilleAt_iff_of_hasFDerivAt hD.fst).2 fun v => ?_
  set ξ : E →L[ℝ] ℝ := p.2 with hξ
  set η : E →L[ℝ] ℝ := (F p).2 with hη
  have hray : HasDerivAt (fun r : ℝ => (p.proj, r • ξ))
      ((0 : E), ξ) 1 := by
    simpa using HasDerivAt.prodMk (hasDerivAt_const (1 : ℝ) p.proj)
      ((hasDerivAt_id (1 : ℝ)).smul_const ξ)
  have hray' : HasDerivAt (fun r : ℝ => ((F p).proj, r • η))
      ((0 : E), η) 1 := by
    simpa using HasDerivAt.prodMk (hasDerivAt_const (1 : ℝ) (F p).proj)
      ((hasDerivAt_id (1 : ℝ)).smul_const η)
  have hc := HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hD hray (Prod.ext rfl (one_smul ℝ ξ).symm)
  have hZ : D ((0 : E), ξ) = ((0 : E), η) :=
    hc.unique (hray'.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds one_pos)
      fun r hr => congrArg toPair (hhom r hr)))
  have := hω ((0 : E), ξ) v
  rw [hZ] at this
  simp [CotangentSpace.symplecticForm] at this
  exact this

end MicrolocalSheaf
