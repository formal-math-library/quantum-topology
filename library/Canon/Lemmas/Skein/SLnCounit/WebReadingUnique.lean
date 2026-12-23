/-
Two readings that present one web of the half-plane.
-/
import Canon.Lemmas.Skein.SLnCounit.WebReading
import Canon.Lemmas.Skein.SLnCounit.WebReadingChange
import Canon.Lemmas.Skein.SLnWebs.Parametrisation

/-!
# Presentations of one web

Two readings that present the same stated web of the half-plane are readings of nets that differ
by a renumbering which keeps the states, and after renumbering they are joined by a continuous
family of readings of webs.

## Main results

* `Skein.SLnCounit.Net.Fits.exists_renumbering`: nets fitting corresponding edges are renumberings.
* `Skein.SLnCounit.Reading.Presents.exists_renumbering_family`: presentations of one web.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} {N N' : Net n}

/-- **Nets that fit edge systems with corresponding ends are renumberings of one another**, with
the given bijections of loops and edges. -/
theorem Net.Fits.exists_renumbering (hn : n ≠ 0) {e : Fin N.edges → ℝ → HalfPlaneTangent}
    {e' : Fin N'.edges → ℝ → HalfPlaneTangent} (h : N.Fits e) (h' : N'.Fits e')
    (π : Fin N.loops ≃ Fin N'.loops) (τ : Fin N.edges ≃ Fin N'.edges)
    (hτ : ∀ x : Fin N.edges × Bool, (endFrame e' (τ x.1, x.2)).proj = (endFrame e x).proj) :
    ∃ r : N.Renumbering N', r.loops = π ∧ r.edges = τ := by
  classical
  -- corresponding ends are both on the wall or both inner
  have hinl : ∀ i : Fin N.ends, ∃ k, N'.attach (τ (N.freeEnd i).1, (N.freeEnd i).2) = .inl k :=
    fun i => by
      cases hc : N'.attach (τ (N.freeEnd i).1, (N.freeEnd i).2) with
      | inl k => exact ⟨k, rfl⟩
      | inr v => exact absurd ((hτ (N.freeEnd i)).symm ▸ h.mem_boundary _ i
          ((N.attach_eq_inl _ _).2 rfl)) ((mem_interior_halfPlane_iff _).1 (h'.mem_interior _ v hc))
  have hleg : ∀ v : Fin N.vertices, ∃ x, N.attach x = .inr v := fun v =>
    nonempty_of_ncard_ne_zero ((N.card_legs v).trans_ne hn)
  choose leg hleg using hleg
  have hinr : ∀ u, ∃ w, N'.attach (τ (leg u).1, (leg u).2) = .inr w := by
    intro u
    cases hc : N'.attach (τ (leg u).1, (leg u).2) with
    | inl k =>
      exact absurd (hτ (leg u) ▸ h'.mem_boundary _ k hc)
        ((mem_interior_halfPlane_iff _).1 (h.mem_interior _ u (hleg u)))
    | inr w => exact ⟨w, rfl⟩
  choose g hg using hinl
  choose κ hκ using hinr
  have hfree : ∀ i, N'.freeEnd (g i) = (τ (N.freeEnd i).1, (N.freeEnd i).2) := fun i =>
    (N'.attach_eq_inl _ _).1 (hg i)
  -- the end points keep their order
  have hmono : StrictMono g := fun i j hij => h'.strictMono_height.lt_iff_lt.1 (by
    show (endFrame e' (N'.freeEnd (g i))).proj.2 < (endFrame e' (N'.freeEnd (g j))).proj.2
    rw [hfree, hfree, hτ, hτ]
    exact h.strictMono_height hij)
  have hsurj : Function.Surjective g := fun k => by
    set y := N'.freeEnd k with hy
    have hyk : N'.attach y = .inl k := (N'.attach_eq_inl _ _).2 rfl
    have hp : (endFrame e (τ.symm y.1, y.2)).proj = (endFrame e' y).proj := by
      rw [← hτ, Equiv.apply_symm_apply]
    cases hc : N.attach (τ.symm y.1, y.2) with
    | inl i =>
      refine ⟨i, Sum.inl_injective ((hg i).symm.trans ?_)⟩
      rw [(N.attach_eq_inl _ _).1 hc, Equiv.apply_symm_apply, Prod.mk.eta, hyk]
    | inr v =>
      exact absurd (hp ▸ h'.mem_boundary _ k hyk)
        ((mem_interior_halfPlane_iff _).1 (h.mem_interior _ v hc))
  have hends : N.ends = N'.ends := by
    simpa using Fintype.card_congr (Equiv.ofBijective g ⟨hmono.injective, hsurj⟩)
  have hg' : g = Fin.cast hends :=
    (hmono.range_inj (Fin.castOrderIso hends).strictMono).1
      (hsurj.range_eq.trans (Fin.castOrderIso hends).surjective.range_eq.symm)
  -- the vertices correspond by their points
  have hκ' : ∀ x v, N.attach x = .inr v → N'.attach (τ x.1, x.2) = .inr (κ v) := fun x v hx =>
    (h'.vertex_iff _ _ _ (hκ v)).2 (by
      rw [hτ, hτ]
      exact (h.vertex_iff _ x v (hleg v)).1 hx)
  have hinj : Function.Injective κ := fun v w hvw => by
    have h1 := (h'.vertex_iff _ _ _ (hκ v)).1 (hvw ▸ hκ w)
    rw [hτ, hτ] at h1
    exact Sum.inr_injective (((h.vertex_iff _ _ v (hleg v)).2 h1).symm.trans (hleg w))
  have hsurj' : Function.Surjective κ := fun w => by
    obtain ⟨y, hy⟩ : ∃ y, N'.attach y = .inr w :=
      nonempty_of_ncard_ne_zero ((N'.card_legs w).trans_ne hn)
    have hp : (endFrame e (τ.symm y.1, y.2)).proj = (endFrame e' y).proj := by
      rw [← hτ, Equiv.apply_symm_apply]
    cases hc : N.attach (τ.symm y.1, y.2) with
    | inl i =>
      exact absurd (hp ▸ h.mem_boundary _ i hc)
        ((mem_interior_halfPlane_iff _).1 (h'.mem_interior _ w hy))
    | inr v =>
      refine ⟨v, Sum.inr_injective ((hκ' _ v hc).symm.trans ?_)⟩
      rw [Equiv.apply_symm_apply, Prod.mk.eta, hy]
  refine ⟨⟨π, τ, Equiv.ofBijective κ ⟨hinj, hsurj'⟩, hends, fun x => ?_⟩, rfl, rfl⟩
  cases hc : N.attach x with
  | inl i =>
    rw [← (N.attach_eq_inl _ _).1 hc, hg i, hg']
    rfl
  | inr v => exact hκ' x v hc

/-- An equivalent framing stays equivalent in cube coordinates. -/
theorem cubeTangent_combination {F : ℝ → HalfPlaneTangent} {G : HalfPlaneTangent} {s : Set ℝ}
    {t b a : ℝ} (hp : G.proj = (F t).proj)
    (h : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) G.2
      (b • (show EuclideanSpace ℝ (Fin 2) × ℝ from (F t).2) +
        a • (show EuclideanSpace ℝ (Fin 2) × ℝ from curveVelocity F s t))) :
    (cubeTangent G).2 = b • (cubeTangent (F t)).2 + a • cubeVelocity F s t :=
  (congrArg₂ (fun (L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ × ℝ × ℝ) v => L v)
    (congrArg cubeDeriv hp) h).trans (by rw [map_add, map_smul, map_smul]; rfl)

/-- A reparametrisation of loops is a change of time. -/
theorem isLoopTime_of_isReparametrisation {F G : ℝ → HalfPlaneTangent} {φ : ℝ → ℝ}
    (h : IsReparametrisation F G univ φ) (hper : ∀ t, φ (t + 1) = φ t + 1) :
    IsLoopTime φ (deriv φ) where
  add_one := hper
  hasDeriv t := ((contDiffOn_univ.1 h.1).differentiable (by simp) t).hasDerivAt
  continuous_deriv := (contDiffOn_univ.1 h.1).continuous_deriv (by simp)
  deriv_pos t := by simpa using h.2.2.1 t (mem_univ t)

/-- A reparametrisation of edges is a change of time. -/
theorem isEdgeTime_of_isReparametrisation {F G : ℝ → HalfPlaneTangent} {φ : ℝ → ℝ}
    (h : IsReparametrisation F G (Icc 0 1) φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    IsEdgeTime φ (derivWithin φ (Icc 0 1)) where
  map_zero := h0
  map_one := h1
  hasDeriv t ht := (h.1.differentiableOn (by simp) t ht).hasDerivWithinAt
  continuous_deriv := h.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  deriv_pos := h.2.2.1

/-- Readings of reparametrised circles and edges are readings of the same curves. -/
theorem sameCurves_of_isReparametrisation {γ δ : Reading N}
    {c c₂ : Fin N.loops → ℝ → HalfPlaneTangent} {e e₂ : Fin N.edges → ℝ → HalfPlaneTangent}
    (hγ : γ.Reads c e) (hδ : δ.Reads c₂ e₂) {φ : Fin N.loops → ℝ → ℝ} {ψ : Fin N.edges → ℝ → ℝ}
    (hφ : ∀ i, IsReparametrisation (c i) (c₂ i) univ (φ i) ∧ ∀ t, φ i (t + 1) = φ i t + 1)
    (hψ : ∀ j, IsReparametrisation (e j) (e₂ j) (Icc 0 1) (ψ j) ∧ ψ j 0 = 0 ∧ ψ j 1 = 1) :
    Reading.SameCurves γ δ φ (fun i => deriv (φ i)) ψ
      fun j => derivWithin (ψ j) (Icc 0 1) where
  loopTime i := isLoopTime_of_isReparametrisation (hφ i).1 (hφ i).2
  edgeTime j := isEdgeTime_of_isReparametrisation (hψ j).1 (hψ j).2.1 (hψ j).2.2
  loop i t := by rw [hγ.loop_eq, hδ.loop_eq, ((hφ i).1.2.2.2.1 t (mem_univ t)).1]
  edge j t ht := by
    rw [hγ.edge_eq j t ht, hδ.edge_eq j _ ((hψ j).1.2.1.1 ht), ((hψ j).1.2.2.2.1 t ht).1]
  loopFraming i t := by
    obtain ⟨b, a, -, -, hba⟩ := (hφ i).1.2.2.2.2
    refine ⟨b t, a t, (hba t (mem_univ t)).1, ?_⟩
    rw [hδ.loopFraming_eq, hγ.loopFraming_eq, hγ.loopVel_eq]
    exact cubeTangent_combination ((hφ i).1.2.2.2.1 t (mem_univ t)).1 (hba t (mem_univ t)).2
  edgeFraming j t ht := by
    obtain ⟨b, a, -, -, hba⟩ := (hψ j).1.2.2.2.2
    refine ⟨b t, a t, (hba t ht).1, ?_⟩
    rw [hδ.edgeFraming_eq j _ ((hψ j).1.2.1.1 ht), hγ.edgeFraming_eq j t ht, hγ.edgeVel_eq j t ht]
    exact cubeTangent_combination ((hψ j).1.2.2.2.1 t ht).1 (hba t ht).2

/-- A renumbered reading reads the renumbered circles and edges. -/
theorem Reading.Reads.pull {γ : Reading N'} {c : Fin N'.loops → ℝ → HalfPlaneTangent}
    {e : Fin N'.edges → ℝ → HalfPlaneTangent} (h : γ.Reads c e) (r : N.Renumbering N') :
    (r.pull γ).Reads (fun i => c (r.loops i)) fun j => e (r.edges j) :=
  ⟨fun _ => h.loop_eq _, fun _ => h.loopVel_eq _, fun _ => h.loopFraming_eq _,
    fun _ => h.edge_eq _, fun _ => h.edgeVel_eq _, fun _ => h.edgeFraming_eq _⟩

/-- **Two presentations of one web**: the nets differ by a renumbering that keeps the states, and
the readings are joined, after renumbering, by a continuous family of readings of webs. -/
theorem Reading.Presents.exists_renumbering_family (hn : n ≠ 0) {γ : Reading N} {γ' : Reading N'}
    {σ : Fin N.ends → Fin n} {σ' : Fin N'.ends → Fin n}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (h : γ.Presents σ W)
    (h' : γ'.Presents σ' W) :
    ∃ r : N.Renumbering N', (∀ i, σ' (Fin.cast r.ends_eq i) = σ i) ∧
      ∃ Γ : ℝ → Reading N, Reading.IsContinuousFamily Γ (Icc 0 1) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, (Γ u).IsWeb) ∧ Γ 0 = γ ∧ Γ 1 = r.pull γ' := by
  have hT : T2Space (EuclideanHalfSpace 2) := inferInstanceAs (T2Space {x : EuclideanSpace ℝ _ // _})
  obtain ⟨c, e, s, hp, hf, hv, hs, hN, hr, hσ⟩ := h
  obtain ⟨c', e', s', hp', hf', hv', hs', hN', hr', hσ'⟩ := h'
  obtain ⟨π, τ, hπ, hτ, hend⟩ :=
    hp.exists_reparametrisation hp' (hf.symm.trans hf') (hv.symm.trans hv')
  obtain ⟨r, rfl, rfl⟩ := Net.Fits.exists_renumbering hn hN hN' π τ hend
  choose φ hφ using hπ
  choose ψ hψ using hτ
  refine ⟨r, fun i => ?_, (sameCurves_of_isReparametrisation hr (hr'.pull r) hφ hψ).exists_family
    (hr.isWeb hp hN) (r.isWeb_pull (hr'.isWeb hp' hN'))⟩
  rw [hσ, hσ', r.freeEnd_eq]
  exact IsWebParam.states_eq hp' (hs.symm.trans hs')
    (hN.mem_boundary _ i ((N.attach_eq_inl _ _).2 rfl)) (hend (N.freeEnd i))

end Skein.SLnCounit

end
