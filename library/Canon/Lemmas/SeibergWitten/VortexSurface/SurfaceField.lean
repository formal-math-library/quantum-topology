/-
Sections of the spinor line bundle given by functions on a surface near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscPoint
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphOperator

/-!
# Sections given by functions on a surface near a curve

Let a section `σ` of the spinor line bundle be zero along a surface near a holomorphic curve, given
by a function `f` in the discs normal to the curve. The derivative of `σ` along these discs turns
functions on the curve into sections of the line bundle over the surface. We extend those with
compact support from the surface to the whole space.

## Main results

* `SeibergWitten.VortexSurface.injective_mfderiv_moved`: surfaces near a curve are immersed.
* `SeibergWitten.VortexSurface.exists_isTestField_discDeriv`: the extension.
-/

open Complex EmbeddedContact EmbeddedContact.Ends FarFloer.Taubes Filter Manifold
open MonopoleFloer Set SeibergWitten.LargeField
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion Topology

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {C : Parametrisation Y}
  {b : C.Domain → ℝ × Space} {X : C.Domain → ℂ} {E : TangentBundle (𝓡 3) Y → Y}

/-- Surfaces near a curve are immersed. -/
theorem injective_mfderiv_moved {f : C.Domain → ℂ} {z : C.Domain}
    (hG : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun q : C.Domain × ℂ => (constantMove α J E C b q.2).map q.1) (z, f z))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (hX : X z ≠ 0)
    (hD : (normalDeriv α J E C b X z (f z)).IsInvertible) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (moved E C (frameSection α J C b f ())).map z) := by
  intro a a' h
  have h1 (a : ℂ) := (mfderiv_map (mfderiv_moved (X := X) hG hf).1 a).trans
    ((congrArg _ (mul_div_cancel₀ a hX).symm).trans (curveDeriv_moved (Y := X) hG hf (a / X z)))
  have h2 := congrArg Prod.fst (hD.injective ((h1 a).symm.trans (h.trans (h1 a'))))
  exact (div_left_inj' hX).1 h2

variable {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ}
  {T₀ : C.Domain → ℂ →L[ℝ] ℂ} {A₀ : C.Domain → ℝ → ℂ →L[ℝ] ℂ} {r₁ : ℝ}

/-- The derivatives of a section along the normal discs are smooth. -/
theorem contDiffAt_discDeriv [T2Space C.Domain] (hC : IsFramedCurve α J C ς q b X T₀ A₀) {x₁ : Y}
    {κ : ℂ → C.Domain} {U : Set ℂ} (hbox : IsNormalBox α J E C b X r₁ x₁ κ U) {ζ : ℂ} (hζ : ζ ∈ U)
    {σ : ℝ → Y → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    {f : C.Domain → ℂ} (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (κ ζ)) (hfr : ‖f (κ ζ)‖ < r₁) :
    ContDiffAt ℝ ∞ (fun ζ => discDeriv α J E C b σ f (κ ζ)) ζ := by
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  obtain ⟨b₀, hκ, -⟩ := hbox.exists_isCoordinate
  have hκs := hκ.contMDiffOn.contMDiffAt (hκ.isOpen.mem_nhds hζ)
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun x : ℂ × ℂ => (κ x.1, x.2))
      (ζ, f (κ ζ)) :=
    (ContMDiffAt.comp (g := κ) (ζ, f (κ ζ)) hκs contDiffAt_fst.contMDiffAt).prodMk
      contDiffAt_snd.contMDiffAt
  have h2 := ContMDiffAt.comp (g := fun p : ℝ × Y => σ p.1 p.2) (ζ, f (κ ζ)) (hσ _)
    (ContMDiffAt.comp (g := fun q : C.Domain × ℂ => (constantMove α J E C b q.2).map q.1)
      (ζ, f (κ ζ)) (hbox.contMDiffAt_constantMove hCs hζ hfr) h1)
  exact ContDiffAt.fderiv (f := fun ζ w => let p := (constantMove α J E C b w).map (κ ζ); σ p.1 p.2)
    h2.contDiffAt (ContMDiffAt.comp (g := f) ζ hf hκs).contDiffAt (by simp)

variable [T2Space Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u (fun _ => v) Ω σ P B)
  {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R)
  [T2Space C.Domain] (hC : IsFramedCurve α J C ς q b X T₀ A₀) {f g : C.Domain → ℂ}
  (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.interior)
  {W : C.Domain → ℝ × Y} (hW : W = (moved E C (frameSection α J C b f ())).map)
  (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g C.interior)

include hu hu0 hv hv1 hσ hd hC hf hW

/-- The centres of the discs near a point of the surface. -/
private theorem exists_centre {x₁ : Y} {κ : ℂ → C.Domain} {U : Set ℂ}
    (hbox : IsNormalBox α J E C b X r₁ x₁ κ U) (hfr : ∀ ζ ∈ U, ‖f (κ ζ)‖ < r₁) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ U) (hΩ : W (κ ζ₀) ∈ interior Ω)
    (h0 : ∀ᶠ z in 𝓝 (κ ζ₀), σ (W z).1 (W z).2 = 0) :
    ∃ (N : Set (ℝ × Y)) (T : ℝ × Y → ℂ), IsOpen N ∧ W (κ ζ₀) ∈ N ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ T N ∧
        ∀ p ∈ N, T p ∈ U ∧ foot p = W (κ (T p)) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  obtain ⟨b₀, hκ, -⟩ := hbox.exists_isCoordinate
  obtain ⟨t, ht0, ht, hζt⟩ := eventually_nhds_iff.1 h0
  have hU₀ := hκ.contMDiffOn.continuousOn.isOpen_inter_preimage hκ.isOpen ht
  have hκs {ζ : ℂ} (hζ : ζ ∈ U) := hκ.contMDiffOn.contMDiffAt (hκ.isOpen.mem_nhds hζ)
  have hfs {ζ : ℂ} (hζ : ζ ∈ U) :=
    hf.contMDiffAt (isOpen_punctured.mem_nhds (hκ.mem_interior hζ))
  have hG {ζ : ℂ} (hζ : ζ ∈ U) := hbox.contMDiffAt_constantMove hCs hζ (hfr ζ hζ)
  have hWs {ζ : ℂ} (hζ : ζ ∈ U) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W (κ ζ) := by
    rw [hW]
    exact ContMDiffAt.comp (g := fun q : C.Domain × ℂ => (constantMove α J E C b q.2).map q.1)
      (κ ζ) (hG hζ) (contMDiffAt_id.prodMk (hfs hζ))
  have hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (W ∘ κ) (U ∩ κ ⁻¹' t) := fun ζ hζ =>
    (ContMDiffAt.comp (g := W) ζ (hWs hζ.1) (hκs hζ.1)).contMDiffWithinAt
  have hX0 : X (κ ζ₀) ≠ 0 := hC.isSurfaceField.ne_zero _ (hκ.mem_interior hζ₀)
  -- the surface is immersed
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ × Space,
    L = mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (W ∘ κ) ζ₀ := ⟨_, rfl⟩
  have hinj : Function.Injective L := fun a a' h => by
    have h1 := injective_mfderiv_moved (X := X) ((hG hζ₀).mdifferentiableAt (by simp))
      ((hfs hζ₀).mdifferentiableAt (by simp)) hX0 (hbox.isInvertible_normalDeriv hζ₀ (hfr _ hζ₀))
    rw [← hW] at h1
    rw [hL, (((hWs hζ₀).mdifferentiableAt (by simp)).hasMFDerivAt.comp ζ₀
      ((hκs hζ₀).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv] at h
    exact mul_right_cancel₀ (mul_ne_zero ((map_ne_zero conj).2 (hκ.ne_zero hζ₀)) hX0)
      ((hκ.mfderiv_apply hζ₀ a).symm.trans ((h1 h).trans (hκ.mfderiv_apply hζ₀ a')))
  obtain ⟨h, hh⟩ := surjective_tangentVector (he := he) (p := (W ∘ κ) ζ₀) (L 1)
  obtain ⟨h', hh'⟩ := surjective_tangentVector (he := he) (p := (W ∘ κ) ζ₀) (L I)
  have hl : LinearIndependent ℝ ![h, h'] := LinearIndependent.pair_iff.2 fun s t hst => by
    have h1 := tangentVector_smul_add_smul (e := e) ((W ∘ κ) ζ₀) s t h h'
    have h2 := tangentVector_smul_add_smul (e := e) ((W ∘ κ) ζ₀) 0 0 h h'
    rw [zero_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at h2
    rw [hst, hh, hh', h2] at h1
    have h2 : s • (1 : ℂ) + t • I = 0 := hinj (by
      rw [map_add, map_smul, map_smul, map_zero]
      exact h1.symm)
    exact ⟨by simpa using congrArg re h2, by simpa using congrArg im h2⟩
  rw [hL] at hh hh'
  obtain ⟨T, hT0, -, hTs, -, hT⟩ := exists_discCoordinates hn hn1 (hv.comp contMDiff_snd)
    (fun _ => hv1) hσ.contMDiff hσ.imQ_mul hd hU₀ hF (fun ζ hζ => ht0 _ hζ.2) ⟨hζ₀, hζt⟩
    (hσ.mem_regularSet hn1 (fun _ => hv1) (interior_subset hΩ) (ht0 _ hζt)) hh.symm hh'.symm hl
  exact ⟨T.source, fun p => (T p).1, T.open_source, hT0,
    contDiff_fst.contMDiff.comp_contMDiffOn hTs, fun p hp => ⟨(hT p hp).2.1.1, (hT p hp).2.2.1⟩⟩

/-- The section near a point of the surface. -/
private theorem exists_contMDiffOn_discDeriv {g : C.Domain → ℂ}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g C.interior) {x₁ : Y} {κ : ℂ → C.Domain} {U : Set ℂ}
    (hbox : IsNormalBox α J E C b X r₁ x₁ κ U) (hfr : ∀ ζ ∈ U, ‖f (κ ζ)‖ < r₁) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ U) (hΩ : W (κ ζ₀) ∈ interior Ω)
    (h0 : ∀ᶠ z in 𝓝 (κ ζ₀), σ (W z).1 (W z).2 = 0) :
    ∃ N ∈ 𝓝 (W (κ ζ₀)), ∃ G : ℝ × Y → ℍ[ℝ],
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ G N ∧ ∀ p ∈ N,
        G p ∈ lineSpace (v p.2) (direction he u p.2) ∧
        (σ p.1 p.2 = 0 → ∃ z ∈ C.interior, W z = p ∧ G p = discDeriv α J E C b σ f z (g z)) := by
  obtain ⟨N, T, hN, hWN, hTs, hT⟩ :=
    exists_centre hu hu0 hv hv1 hσ hd hC hf hW hbox hfr hζ₀ hΩ h0
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  obtain ⟨b₀, hκ, -⟩ := hbox.exists_isCoordinate
  have hκs {ζ : ℂ} (hζ : ζ ∈ U) := hκ.contMDiffOn.contMDiffAt (hκ.isOpen.mem_nhds hζ)
  have hfs {ζ : ℂ} (hζ : ζ ∈ U) :=
    hf.contMDiffAt (isOpen_punctured.mem_nhds (hκ.mem_interior hζ))
  have hP (p : ℝ × Y) := isProj_alphaMap (hv1 p.2) (hn1 p.2)
  refine ⟨N, hN.mem_nhds hWN, fun p => alphaMap (v p.2) (direction he u p.2)
    (discDeriv α J E C b σ f (κ (T p)) (g (κ (T p)))), fun p hp => ?_,
      fun p hp => ⟨(hP p).map_mem _, fun hp0 => ?_⟩⟩
  · obtain ⟨h1, -⟩ := hT p hp
    have h2 := (contDiffAt_discDeriv hC hbox h1 hσ.contMDiff (hfs h1) (hfr _ h1)).clm_apply
      (ContMDiffAt.comp (g := g) (T p)
        (hg.contMDiffAt (isOpen_punctured.mem_nhds (hκ.mem_interior h1))) (hκs h1)).contDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun p => discDeriv α J E C b σ f (κ (T p)) (g (κ (T p)))) p :=
      h2.contMDiffAt.comp p (hTs.contMDiffAt (hN.mem_nhds hp))
    have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
        (fun p : ℝ × Y => alphaMap (v p.2) (direction he u p.2)) p :=
      contMDiff_alphaMap (v := fun _ => v) hn (hv.comp contMDiff_snd) p
    exact (h4.clm_apply h3).contMDiffWithinAt
  · obtain ⟨h1, h2⟩ := hT p hp
    rw [hd.eq_self p hp0] at h2
    refine ⟨κ (T p), hκ.mem_interior h1, h2.symm, (hP p).map_id _ ?_⟩
    have h3 : (constantMove α J E C b (f (κ (T p)))).map (κ (T p)) = p :=
      (congrFun hW _).symm.trans h2.symm
    obtain ⟨S, hS⟩ : ∃ S : ℝ × Space →L[ℝ] ℍ[ℝ], HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => σ p.1 p.2) p S :=
        ⟨_, ((hσ.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt⟩
    obtain ⟨h, hh⟩ := surjective_tangentVector (he := he) (p := p)
      (normalDeriv α J E C b X (κ (T p)) (f (κ (T p))) (0, g (κ (T p))))
    have h5 := (discDeriv_eq_mfderiv (X := X) ((hbox.contMDiffAt_constantMove hCs h1
      (hfr _ h1)).mdifferentiableAt (by simp)) (h3.symm ▸ hS)).2 (g (κ (T p)))
    rw [h5, ← hh, ← pathDeriv_eq_mfderiv hS]
    exact imQ_mul_pathDeriv (v := fun _ => v) hn (hv.comp contMDiff_snd) hS.mdifferentiableAt
      (.of_forall fun q => hσ.imQ_mul q.1 q.2) hp0 h

/-- The derivative of the section `σ` along the normal discs, times a function with compact support
on the surface, extends to a section of the line bundle with compact support. -/
theorem exists_isTestField_discDeriv [CompactSpace C.Domain] {n : ℕ} {x₀ : Fin n → Y}
    {κ : Fin n → ℂ → C.Domain} {U : Fin n → Set ℂ}
    (hbox : ∀ j, IsNormalBox α J E C b X r₁ (x₀ j) (κ j) (U j))
    (hcover : C.interior ⊆ ⋃ j, κ j '' U j)
    (hfr : ∀ z ∈ C.interior, ‖f z‖ < r₁) (hWi : InjOn W C.interior) {g : C.Domain → ℂ}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g C.interior) (hgs : tsupport g ⊆ C.interior)
    (hgσ : ∀ z ∈ tsupport g, W z ∈ interior Ω ∧ ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) :
    ∃ η : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧
      (∀ t y, imQ (v y) * η t y = η t y * imQ (direction he u y)) ∧
      (∀ z ∈ C.interior, σ (W z).1 (W z).2 = 0 →
        η (W z).1 (W z).2 = discDeriv α J E C b σ f z (g z)) ∧
      ∀ t y, σ t y = 0 → (t, y) ∉ W '' tsupport g → η t y = 0 := by
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  have hWc : ContinuousOn W C.interior := fun z hz => by
    obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
    rw [hW]
    exact (ContMDiffAt.comp (g := fun q : C.Domain × ℂ => (constantMove α J E C b q.2).map q.1)
      (κ j ζ) ((hbox j).contMDiffAt_constantMove hCs hζ (hfr _ hz))
      (contMDiffAt_id.prodMk (hf.contMDiffAt
        (isOpen_punctured.mem_nhds hz)))).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ : ∃ K, K = W '' tsupport g := ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [hK]
    exact (isClosed_tsupport g).isCompact.image_of_continuousOn (hWc.mono hgs)
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hKc
  have hg0 {z : C.Domain} (hz : W z ∉ K) : g z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz (hK ▸ mem_image_of_mem W h)
  obtain ⟨A, hA⟩ : ∃ A : ℝ × Y → Set ℍ[ℝ], A = fun p => {a | (σ p.1 p.2 = 0 ∧
    ((∃ z ∈ C.interior, W z = p ∧ a = discDeriv α J E C b σ f z (g z)) ∨ p ∉ K ∧ a = 0)) ∨
      p ∉ K' ∧ a = 0} := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓘(ℝ, ℝ).prod (𝓡 3)) (n := ⊤)
    (t := fun p : ℝ × Y => (lineSpace (v p.2) (direction he u p.2) : Set ℍ[ℝ]) ∩ ⋂ a ∈ A p, {a})
    (fun p => (Submodule.convex _).inter (convex_iInter₂ fun a _ => convex_singleton a))
    fun p => by
      by_cases hp : p ∈ K
      · obtain ⟨z₀, hz₀, rfl⟩ : p ∈ W '' tsupport g := hK ▸ hp
        obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover (hgs hz₀))
        obtain ⟨b₀, hκ, -⟩ := (hbox j).exists_isCoordinate
        obtain ⟨N, hN, G, hGs, hG⟩ := exists_contMDiffOn_discDeriv hu hu0 hv hv1 hσ hd hC hf
          hW hg (hbox j) (fun ζ hζ => hfr _ (hκ.mem_interior hζ)) hζ (hgσ _ hz₀).1 (hgσ _ hz₀).2
        refine ⟨N ∩ interior K', inter_mem hN (isOpen_interior.mem_nhds (hKK' hp)), G,
          hGs.mono inter_subset_left, fun p hp => ⟨(hG p hp.1).1, mem_iInter₂.2 fun a ha => ?_⟩⟩
        rw [hA] at ha
        obtain ⟨h0, h⟩ | ⟨h, -⟩ := ha
        · obtain ⟨z', hz', rfl, h'⟩ := (hG p hp.1).2 h0
          obtain ⟨z, hz, hzz, rfl⟩ | ⟨h, rfl⟩ := h
          · rwa [hWi hz hz' hzz]
          · rw [hg0 h, map_zero] at h'
            exact h'
        · exact absurd (interior_subset hp.2) h
      · refine ⟨Kᶜ, hKc.isClosed.isOpen_compl.mem_nhds hp, fun _ => 0, contMDiffOn_const,
          fun p hp => ⟨zero_mem _, mem_iInter₂.2 fun a ha => ?_⟩⟩
        rw [hA] at ha
        obtain ⟨-, ⟨z, -, rfl, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl⟩ := ha
        · rw [hg0 hp, map_zero]
          rfl
        · rfl
        · rfl
  have hη' (p : ℝ × Y) (a : ℍ[ℝ]) (ha : a ∈ A p) : η p = a := mem_iInter₂.1 (hη p).2 a ha
  rw [hA] at hη'
  exact ⟨fun t y => η (t, y), ⟨η.contMDiff, .intro hK' fun p hp => hη' p 0 (.inr ⟨hp, rfl⟩),
    subset_univ _⟩, fun t y => (hη (t, y)).1,
      fun z hz h0 => hη' _ _ (.inl ⟨h0, .inl ⟨z, hz, rfl, rfl⟩⟩),
        fun t y h0 h => hη' _ 0 (.inl ⟨h0, .inr ⟨hK ▸ h, rfl⟩⟩)⟩

end SeibergWitten.VortexSurface
