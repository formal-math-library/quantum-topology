/-
The classes of a curve with a further point leave every compact set only at the special points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ForgetNearlyWithin
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetFibre.Points
import Canon.Lemmas.StableMappingClass.Recon.Framed.VectorRigidity

/-!
# Properness of the classes of a further point

If the classes of a curve with a further point converge to the class with the point `x`, the
points have a subsequence converging to the image of `x` under an automorphism: forgetting the
further point makes the deformations approximations of the curve by itself, which are rigid.

## Main results

* `StableMappingClass.Recon.exists_tendsto_of_tendsto_freeClass`: the subsequence.
* `StableMappingClass.Recon.exists_preimage_subset`: small preimages of small sets.
* `StableMappingClass.Recon.isCompact_preimage_freeClass`: compact preimages of compact sets.
-/

open Set Function Filter Metric Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ} {C : StableNodalCurve g n}

/-- **Rigidity of the further point.** -/
theorem exists_tendsto_of_tendsto_freeClass {u : ℕ → FreePoint C} {x : FreePoint C}
    (hu : Tendsto (fun k => freeClass C (u k)) atTop (𝓝 (freeClass C x))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ σ ∈ automorphisms C,
      Tendsto (fun m => (u (φ m)).1) atTop (𝓝 (σ x.1)) := by
  classical
  obtain ⟨C', e, heP, hem⟩ := exists_isPresented_snoc x
  choose D d hdP hdm using fun k => exists_isPresented_snoc (u k)
  have hD : Tendsto (fun k => StableNodalCurve.Moduli.mk (D k)) atTop (𝓝 (.mk C')) := by
    rw [← freeClass_eq ⟨e, heP, hem⟩]
    exact hu.congr fun k => freeClass_eq ⟨d k, hdP k, hdm k⟩
  have := C'.compactSpace
  obtain ⟨z, hz⟩ := exists_isCoordinateSystem
    (p := Sum.elim (toNodalCurve C').branch C'.mark)
    ((toNodalCurve C').injective_branch.sumElim C'.injective_mark
      fun p m hpm => C'.mark_ne_branch m p hpm.symm)
  set w := fun s => z (Sum.map id (Fin.castSucc : Fin n → Fin (n + 1)) s) with hwdef
  set r : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2) with hrdef
  have hr : ∀ m, r m ∈ Ioo (0 : ℝ) 1 := fun m =>
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [m.cast_nonneg (α := ℝ)]⟩
  have hK : ∀ m, IsCompact (core w (r m)) ∧ Disjoint (core w (r m)) C'.branchSet := fun m => by
    refine ⟨(isClosed_core fun s => ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (hr m).2.le).trans (hz.1 _).2.2.2)).isCompact,
      Set.disjoint_left.2 fun p hp hb => ?_⟩
    rw [← toNodalCurve_branchSet] at hb
    obtain ⟨⟨k, b⟩, rfl⟩ := hb
    refine hp (.inl (k, b)) ⟨0, mem_ball_self (hr m).1, ?_⟩
    show (z (.inl (k, b))).symm 0 = _
    rw [← (hz.1 (.inl (k, b))).2.2.1, (z (.inl (k, b))).left_inv (hz.1 (.inl (k, b))).2.1]
    rfl
  obtain ⟨φ₀, hφ₀, hdef⟩ := extraction_forall_of_eventually' (P := fun m k =>
      C'.IsDeformationWithin (core w (r m)) (r m) (D k)) fun m =>
    eventually_atTop.1 (tendsto_mk_iff.1 hD _ _ (hK m).1 (hK m).2 (hr m).1)
  -- approximations of the curve by itself
  have hkept : Injective fun s : (Fin C'.nodes × Bool) ⊕ Fin n =>
      Sum.elim (toNodalCurve C').branch C'.mark (Sum.map id Fin.castSucc s) :=
    ((toNodalCurve C').injective_branch.sumElim C'.injective_mark
      fun p i h => C'.mark_ne_branch i p h.symm).comp
        (injective_id.sumMap (Fin.castSucc_injective n))
  have hw : IsCoordinateSystem
      (fun s => Sum.elim (toNodalCurve C').branch C'.mark (Sum.map id Fin.castSucc s)) w :=
    ⟨fun s => hz.1 _, hz.2.comp_of_injective (injective_id.sumMap (Fin.castSucc_injective n))⟩
  obtain ⟨zC, hzC, hren⟩ := exists_renamed_coordinates hw hkept e (q := specialPoint C)
    ((toNodalCurve C).injective_branch.sumElim C.injective_mark
      fun p m h => C.mark_ne_branch m p h.symm)
    (by
      have h1 := heP
      rw [StableNodalCurve.nodePairs, StableNodalCurve.nodePairs, ← range_comp] at h1
      exact h1)
    (fun i => by
      show e.toEquiv (C.mark i) = C'.mark i.castSucc
      rw [hem, Fin.snoc_castSucc])
  have hforget : ∀ m, ∃ h : C'.carrier → C.carrier, IsNearlyWithinBy w (r m) (r m) C h ∧
      h (C'.mark (Fin.last n)) = (u (φ₀ m)).1 := fun m => by
    obtain ⟨h, -, hh, hlast⟩ := exists_isNearlyWithinBy_forget (d (φ₀ m)) (hdP (φ₀ m))
      (fun i => by rw [hdm, Fin.snoc_castSucc]) hz (hr m).1 (hr m).2.le (hdef m)
    exact ⟨_, hh, by rw [comp_apply, hlast, hdm, Fin.snoc_last, Equiv.symm_apply_apply]⟩
  choose h hh hlast using hforget
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun m => (hr m).1⟩
  have H : IsApproximation C zC atTop (fun _ => C) fun m => h m ∘ e.toEquiv :=
    ⟨hzC, r, r, hlim', hlim, Eventually.of_forall fun m => hren _ _ _ _ (hh m)⟩
  have H' : IsApproximation C zC atTop (fun _ => C) fun _ : ℕ => id :=
    ⟨hzC, r, r, hlim', hlim, Eventually.of_forall fun m =>
      isNearlyWithinBy_id hzC (hr m).1 (hr m).2.le (hr m).1.le⟩
  obtain ⟨φ, hφ, γ, hγ, htend⟩ := H.exists_subseq_tendsto_iso H'
  have hxs : x.1 ∉ range (specialPoint C) := fun hx => x.2 (by
    rw [specialPoint, Sum.elim_range, show range (toNodalCurve C).branch = C.branchSet from
      toNodalCurve_branchSet C] at hx
    exact hx.symm)
  refine ⟨φ₀ ∘ φ, hφ₀.comp hφ, γ.toEquiv, ⟨γ, hγ, rfl⟩, fun V hV => mem_map.2 ?_⟩
  obtain ⟨δ, -, N, hN, hev⟩ := htend x.1 hxs V hV
  filter_upwards [hev] with m hm
  obtain ⟨y, hy, hyx⟩ := hm (mem_of_mem_nhds hN)
  rw [id, comp_apply, show e.toEquiv x.1 = C'.mark (Fin.last n) by rw [hem, Fin.snoc_last],
    hlast] at hyx
  show (u (φ₀ (φ m))).1 ∈ V
  rw [← hyx]
  exact hy.1

/-- Automorphisms act on the free points. -/
theorem exists_freePoint_apply {σ : Equiv.Perm C.carrier} (hσ : σ ∈ automorphisms C)
    (x : FreePoint C) : ∃ y : FreePoint C, y.1 = σ x.1 ∧ freeClass C y = freeClass C x :=
  ⟨⟨σ x.1, fun h => x.2 ((free_of_mem_automorphisms hσ).1 h)⟩, rfl,
    (freeClass_eq_iff.2 ⟨σ, hσ, rfl⟩).symm⟩

variable [FirstCountableTopology (StableNodalCurve.Moduli g (n + 1))]

/-- **Small preimages**: an open set of points containing a fibre contains the preimage of a
neighbourhood of its class. -/
theorem exists_preimage_subset {U : Set (FreePoint C)} (hU : IsOpen U) {x : FreePoint C}
    (hfib : freeClass C ⁻¹' {freeClass C x} ⊆ U) :
    ∃ N, IsOpen N ∧ freeClass C x ∈ N ∧ freeClass C ⁻¹' N ⊆ U := by
  by_contra! hno
  obtain ⟨b, hb⟩ := (𝓝 (freeClass C x)).exists_antitone_basis
  have hex : ∀ k, ∃ p : FreePoint C, freeClass C p ∈ b k ∧ p ∉ U := fun k => by
    obtain ⟨N, hNb, hN, hxN⟩ := mem_nhds_iff.1 (hb.mem k)
    obtain ⟨p, hp, hpU⟩ := not_subset.1 (hno N hN hxN)
    exact ⟨p, hNb hp, hpU⟩
  choose p hp hpU using hex
  obtain ⟨φ, -, σ, hσ, hlim⟩ := exists_tendsto_of_tendsto_freeClass (hb.tendsto hp)
  obtain ⟨y, hy, hye⟩ := exists_freePoint_apply hσ x
  have hlim' : Tendsto (fun m => p (φ m)) atTop (𝓝 y) := tendsto_subtype_rng.2 (hy ▸ hlim)
  obtain ⟨m, hm⟩ := (hlim'.eventually (hU.mem_nhds (hfib hye))).exists
  exact hpU _ hm

/-- **Compact preimages**: the preimage of a compact set of point classes is compact. -/
theorem isCompact_preimage_freeClass [T2Space (StableNodalCurve.Moduli g (n + 1))]
    {K : Set (StableNodalCurve.Moduli g (n + 1))} (hK : IsCompact K)
    (hKr : K ⊆ range (freeClass C)) : IsCompact (freeClass C ⁻¹' K) := by
  have := C.compactSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ C.carrier
  rw [Subtype.isCompact_iff]
  refine IsClosed.isCompact (IsSeqClosed.isClosed fun p q hp hq => ?_)
  choose v hv hvp using hp
  obtain ⟨_, hzK, ψ, hψ, hz⟩ := hK.tendsto_subseq hv
  obtain ⟨x, rfl⟩ := hKr hzK
  obtain ⟨φ, hφ, σ, hσ, hlim⟩ := exists_tendsto_of_tendsto_freeClass (u := fun k => v (ψ k)) hz
  obtain ⟨y, hy, hye⟩ := exists_freePoint_apply hσ x
  simp only [hvp, ← hy] at hlim
  rw [tendsto_nhds_unique (hq.comp (hψ.comp hφ).tendsto_atTop) hlim]
  exact ⟨y, by rw [mem_preimage, hye]; exact hzK, rfl⟩

end StableMappingClass.Recon
