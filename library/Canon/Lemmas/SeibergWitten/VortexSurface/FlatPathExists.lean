/-
Data of monopole Floer theory that are flat near closed orbits, near data of a contact form.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FlatLevels
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebPathExists
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinClass
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedField
import Canon.Lemmas.SeibergWitten.VortexSurface.UnitHomotopies

/-!
# Flat data near those of a contact form

The holomorphic currents of index one of a regular structure persist if the contact form and the
structure are made flat in thin tubes around the short closed orbits. The perturbations of monopole
Floer theory change with them, and so does the field of the spin-c structure.

## Main result

* `SeibergWitten.VortexSurface.exists_isFlatPath`
-/

open EmbeddedContact EmbeddedContact.Flat Filter FarFloer.Taubes Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ : ℝ}
  {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **Flat data** near those of a contact form, with their currents of index one. -/
theorem exists_isFlatPath (hn : Manifold3.IsNondegenerateReeb α) (hJ : IsRegularStructure α J)
    (d : FarFloer.Taubes.OrientationData α J) (hP : IsReebPath P o α v)
    (hPJ : leftMul (P.isLocalFrameOn 0) v = complexStructure α J)
    (hPt : (P.datum 0).IsOver o t (.refl (𝓡 3) Y ∞)) (hL : L ≤ L₁) :
    ∃ (n : ℕ) (T ρ : Fin n → ℝ) (Ψ : Fin n → ℝ × ℂ → Y) (H : Fin n → ℝ × ℂ → ℝ) (k g : Y → ℍ[ℝ])
      (C : ℝ), (∀ i, 0 < T i) ∧ (∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i)) ∧
      (Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j})) ∧
      IsUnitHomotopic k ∧ IsUnitHomotopic g ∧
      (∀ i t, turnedFrame k (P.frame 0) 0 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
        turnedFrame k (P.frame 0) 1 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
        turnedFrame k (P.frame 0) 2 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, Complex.I)) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (P' : DataPath Y)
        (α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (v' : Y → Fin 3 → ℝ) (c' : ℝ)
        (S : Fin n → LinearTube (P'.frame 0)),
        IsFlatPath P' o α α' v' L₁ S ∧ IsZeroEnergy P' α' v' c' ∧
        IsThinChange Ψ k g C δ P P' α α' v v' ∧ (P'.datum 0).IsOver o t (.refl (𝓡 3) Y ∞) ∧
        Nonempty (RigidCurrents d Γ L α' (leftMul (P'.isLocalFrameOn 0) v') S) := by
  classical
  have h := hP.isReebFrame
  obtain ⟨n, T, ρ, Ψ, H, B, C, K, hΨ, hd, hγ, hK, hK1, hK0, hframe, hδ⟩ :=
    hJ.exists_rigidCurrents_of_le (Γ := Γ) hn h hPJ d hL
  have hkK : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => K (1, y) :=
    hK.comp (contMDiff_const.prodMk contMDiff_id)
  -- the field of the spin-c structure, turned and of length one
  let q (y : Y) : Fin 3 → ℝ := conjVec (K (1, y)) (P.direction y)
  have hmul {a b : Y → ℍ[ℝ]} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ a)
      (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => a y * b y :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ]) (n := ∞)).comp_contMDiff (ha.prodMk_space hb)
  have hconj {k : Y → ℍ[ℝ]} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k) : ContMDiff (𝓡 3)
      𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => conjVec (k y) (P.direction y) :=
    imVecCLM.contMDiff.comp (hmul (hmul (starQuaternionCLM.contMDiff.comp hk)
      (contMDiff_imQ P.contMDiff_direction)) hk)
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ q := hconj hkK
  have hdot {k : ℍ[ℝ]} (hk : ‖k‖ = 1) (w : Fin 3 → ℝ) : conjVec k w ⬝ᵥ conjVec k w = w ⬝ᵥ w := by
    rw [conjVec_dotProduct_conjVec, Quaternion.normSq_eq_norm_mul_self, hk]
    ring
  have hqq (y) : q y ⬝ᵥ q y = P.direction y ⬝ᵥ P.direction y := hdot (hK1 _) _
  have hq0 (y) : 0 < q y ⬝ᵥ q y := by
    rw [hqq]
    exact (dotProduct_self_star_nonneg (P.direction y)).lt_of_ne
      fun h0 => P.direction_ne_zero y (dotProduct_self_eq_zero.1 h0.symm)
  have hqn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => (√(q y ⬝ᵥ q y))⁻¹ • q y := fun y => by
    have h1 : ContDiffAt ℝ ∞ (fun w : Fin 3 → ℝ => (√(w ⬝ᵥ w))⁻¹ • w) (q y) := by
      have h1 : ContDiffAt ℝ ∞ (fun w : Fin 3 → ℝ => w ⬝ᵥ w) (q y) := by
        simp only [dotProduct]
        fun_prop
      exact ((h1.sqrt (hq0 y).ne').inv (Real.sqrt_pos.2 (hq0 y)).ne').smul contDiffAt_id
    exact h1.contMDiffAt.comp y (hq y)
  obtain ⟨g, hg, r₀, hr₀, hgr⟩ := exists_isUnitHomotopic_turn h.isContactForm.1
    (fun i => (hΨ i).1.1) (fun i => (hΨ i).2.1) hd (m := fun y => (√(q y ⬝ᵥ q y))⁻¹ • q y) hqn
    fun y => by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt (hq0 y).le, inv_mul_cancel₀ (hq0 y).ne']
  refine ⟨n, T, ρ, Ψ, H, fun y => K (1, y), g, C, fun i => (hΨ i).1.1, fun i => (hΨ i).2.1, hd,
    ⟨K, hK, hK1, hK0, fun _ => rfl⟩, hg, hframe, ?_⟩
  filter_upwards [hδ, hP.eventually_isOver (fun i => (hΨ i).1.1) (fun i => (hΨ i).2.1) hd
    ⟨K, hK, hK1, hK0, fun _ => rfl⟩ hg hframe C hPt] with δ hδ hover
  obtain ⟨e', he', α', v', S, h1, h2, h3, h4, ⟨R⟩, h6⟩ := hδ
  obtain ⟨P', hP', rfl, hdir, c', hc'⟩ := exists_isReebPath_of_isReebFrame h1
    (n := fun y => conjVec (K (1, y) * g y) (P.direction y)) (hconj (hmul hkK hg.contMDiff))
    fun y h0 => P.direction_ne_zero y <| dotProduct_self_eq_zero.1 <| by
        rw [← hdot (k := K (1, y) * g y), h0, dotProduct_zero]
        rw [norm_mul, hK1, hg.norm_eq, one_mul]
  have h7 : IsThinChange Ψ (fun y => K (1, y)) g C δ P P' α α' v v' := ⟨h6, fun y => by
    rw [hdir, imQ_conjVec]⟩
  obtain ⟨r, hr, hrS, hr'⟩ : ∃ r > 0, (∀ i, r ≤ (S i).radius) ∧ r ≤ r₀ := by
    have h8 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ i, r ≤ (S i).radius) ∧ r ≤ r₀ :=
      (eventually_all.2 fun i => eventually_of_mem (Ioc_mem_nhdsGT (S i).radius_pos) fun _ h =>
        h.2).and (eventually_of_mem (Ioc_mem_nhdsGT hr₀) fun _ h => h.2)
    exact (eventually_mem_nhdsWithin.and h8).exists
  refine ⟨P', α', v', c', fun i => (S i).shrink hr (hrS i), ?_, hc', h7, hover P' α' v' hP' h7,
    R.nonempty_shrink hr hrS⟩
  have hT i : T i = (S i).period := (h3 i).2.1.symm
  have horb i : (S i).orbit = range fun t => Ψ i (t, 0) := by
    rw [← (h3 i).1]
    refine Subset.antisymm ?_ (range_subset_iff.2 fun t => ⟨(t, 0), rfl, rfl⟩)
    rintro _ ⟨⟨t, z⟩, rfl, rfl⟩
    exact ⟨t, rfl⟩
  have hS i : Manifold3.IsReebOrbit α (fun t => S i (t, 0)) (S i).period := by
    rw [(h3 i).2.1, (h3 i).1]
    exact (hΨ i).1
  refine ⟨hP', h4, h2.shrink hr hrS, fun i => ⟨fun p hp => ?_, fun p hp =>
    h2.field_eq i p (lt_of_lt_of_le hp (hrS i)), fun _ _ => rfl⟩, hS, fun i => (h3 i).2.2.2,
    fun γ τ hγτ hτ => (hγ γ τ hγτ hτ).imp fun i hi => (horb i).trans hi.symm,
    fun i => ⟨ρ i, H i, B i, ?_, (hΨ i).2.2.1, (hΨ i).2.2.2.1, ?_, (h3 i).2.2.1⟩⟩
  rotate_left
  · have h8 := (hΨ i).2.1
    rwa [← (h3 i).1, hT i] at h8
  · have h8 := (hΨ i).2.2.2.2
    rwa [hT i] at h8
  have h8 := hgr i p (lt_of_lt_of_le hp hr')
  rw [← (h3 i).1] at h8
  have h9 : P'.direction (S i p) = √(q (S i p) ⬝ᵥ q (S i p)) • ![-1, 0, 0] := by
    have h9 : imQ (P'.direction (S i p)) = √(q (S i p) ⬝ᵥ q (S i p)) • imQ ![-1, 0, 0] := by
      rw [← h8, hdir, imQ_conjVec, imQ_smul, imQ_conjVec, mul_smul_comm, smul_mul_assoc, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.2 (hq0 _)).ne', one_smul, star_mul]
      noncomm_ring
    rw [← imVec_imQ (P'.direction (S i p)), h9, imVec_smul, imVec_imQ]
  have h10 : 0 < √(q (S i p) ⬝ᵥ q (S i p)) := Real.sqrt_pos.2 (hq0 _)
  generalize √(q (S i p) ⬝ᵥ q (S i p)) = c at h9 h10
  refine (P'.direction_datum 0 (S i p)).trans ?_
  rw [h9, smul_smul, Fin.sum_univ_three]
  simp [Real.sqrt_sq h10.le, h10.ne']

end SeibergWitten.VortexSurface
