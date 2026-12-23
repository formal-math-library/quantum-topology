/-
Smooth trivialisations of ball families near a fibre.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.StableMappingClass.Moduli.Family.Trivialisation
import Canon.Lemmas.StableMappingClass.Recon.Framed.Family

/-!
# Smooth trivialisations of ball families

Near each of its fibres a ball family is, as a family of smooth surfaces with marks, the product
of that fibre with an open set of parameters: the retraction to the fibre and the projection
together are a diffeomorphism onto the product, which takes the sections to the constant ones.

## Main definitions

* `StableMappingClass.Recon.FibreTrivialisation B b₀`: such a product structure.

## Main results

* `StableMappingClass.Recon.BallFamilyData.exists_fibreTrivialisation`: near every fibre one
  exists.
* `StableMappingClass.Recon.FibreTrivialisation.injective_mfderiv`: its slices are immersions.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

/-- A smooth product structure of a ball family over an open set of parameters around `b₀`, with
the fibre at `b₀` as the surface, constant sections and the identity on that fibre. -/
structure FibreTrivialisation (B : BallFamilyData g n d) (b₀ : BallBase d) where
  /-- The parameters. -/
  base : Set (Fin d → ℂ)
  /-- The product structure. -/
  map : (B.curve b₀).carrier × (Fin d → ℂ) → B.total
  /-- The projection to the surface. -/
  retraction : B.total → (B.curve b₀).carrier
  isOpen_base : IsOpen base
  isPreconnected_base : IsPreconnected base
  mem_base : (b₀ : Fin d → ℂ) ∈ base
  base_subset : base ⊆ ball 0 1
  contMDiffOn_map : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ map
    (univ ×ˢ base)
  contMDiffOn_retraction : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) ∞ retraction
    (B.proj ⁻¹' base)
  proj_map : ∀ x, ∀ b ∈ base, B.proj (map (x, b)) = b
  retraction_map : ∀ x, ∀ b ∈ base, retraction (map (x, b)) = x
  map_retraction : ∀ y, B.proj y ∈ base → map (retraction y, B.proj y) = y
  map_centre : ∀ x, map (x, b₀) = B.incl b₀ x
  map_mark : ∀ j, ∀ b ∈ base, map ((B.curve b₀).mark j, b) = B.sect j b

namespace FibreTrivialisation

variable {B : BallFamilyData g n d} {b₀ : BallBase d}

/-- The slices of a trivialisation are smooth. -/
theorem contMDiff_slice (T : FibreTrivialisation B b₀) {b : Fin d → ℂ} (hb : b ∈ T.base) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ fun x => T.map (x, b) :=
  contMDiffOn_univ.1 (T.contMDiffOn_map.comp
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun _ _ => ⟨trivial, hb⟩)

/-- The slices of a trivialisation are immersions. -/
theorem injective_mfderiv (T : FibreTrivialisation B b₀) {b : Fin d → ℂ} (hb : b ∈ T.base)
    (x : (B.curve b₀).carrier) :
    Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (fun x => T.map (x, b)) x) := by
  have hm : B.proj ⁻¹' T.base ∈ 𝓝 (T.map (x, b)) :=
    (T.isOpen_base.preimage B.mdifferentiable_proj.continuous).mem_nhds
      (show B.proj (T.map (x, b)) ∈ T.base by rwa [T.proj_map x b hb])
  have h1 := ((T.contMDiff_slice hb) x).mdifferentiableAt (by simp)
  have h2 := (T.contMDiffOn_retraction.contMDiffAt hm).mdifferentiableAt (by simp)
  have e : T.retraction ∘ (fun x => T.map (x, b)) = id :=
    funext fun x => T.retraction_map x b hb
  have hc := mfderiv_comp x h2 h1
  rw [e, mfderiv_id] at hc
  intro v w h
  have hv := DFunLike.congr_fun hc v
  have hw := DFunLike.congr_fun hc w
  exact hv.trans ((congrArg _ h).trans hw.symm)

end FibreTrivialisation

/-- The real differential of a holomorphic map is its differential. -/
theorem hasMFDerivAt_real {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y] {f : X → Y} {x : X}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x) {L : E →L[ℂ] F}
    (hL : L = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x (L.restrictScalars ℝ) := by
  have hd : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x L := hL ▸ hf.hasMFDerivAt
  exact ⟨hd.1, hd.2.restrictScalars ℝ⟩

/-- At a point of a fibre of a ball family a map with differentiable inverse along the fibre and
the projection together have bijective differential. -/
theorem bijective_mfderiv_prodMk_proj (B : BallFamilyData g n d) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] {ρ : B.total → Y} {b : BallBase d} {x : (B.curve b).carrier}
    (hρ : MDifferentiableAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) ρ (B.incl b x))
    {e : Y → (B.curve b).carrier} (he : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (ρ (B.incl b x)))
    (hinv : ∀ x', e (ρ (B.incl b x')) = x') :
    Bijective (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ))
      (fun y => (ρ y, B.proj y)) (B.incl b x)) := by
  obtain ⟨P, hP⟩ : ∃ P : (Fin (d + 1) → ℂ) →L[ℂ] Fin d → ℂ,
      P = mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) B.proj (B.incl b x) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℂ →L[ℂ] Fin (d + 1) → ℂ,
      I = mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b) x := ⟨_, rfl⟩
  have hπ := hasMFDerivAt_real (B.mdifferentiable_proj (B.incl b x)) hP
  have hi := hasMFDerivAt_real ((B.isFibre_incl b).1 x) hI
  obtain ⟨R, hR⟩ : ∃ R : (Fin (d + 1) → ℂ) →L[ℝ] ℂ,
      HasMFDerivAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) ρ (B.incl b x) R := ⟨_, hρ.hasMFDerivAt⟩
  obtain ⟨E, hE⟩ : ∃ E : ℂ →L[ℝ] ℂ,
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (ρ (B.incl b x)) E := ⟨_, he.hasMFDerivAt⟩
  -- on the fibre the projection is constant and the map has a left inverse
  have hPI : ∀ w, P (I w) = 0 := fun w => by
    have hmem : ∀ x', B.proj (B.incl b x') = (b : Fin d → ℂ) := fun x' =>
      (B.isFibre_incl b).2.2.2.1.subset (mem_range_self x')
    have hc := ((hπ.comp x hi).congr_of_eventuallyEq (f₁ := fun _ => (b : Fin d → ℂ))
      (Eventually.of_forall fun x' => (hmem x').symm)).mfderiv.symm.trans mfderiv_const
    exact DFunLike.congr_fun hc w
  have hEI : ∀ w, E (R (I w)) = w := fun w => by
    have hc := ((hE.comp x (hR.comp x hi)).congr_of_eventuallyEq (f₁ := id)
      (Eventually.of_forall fun x' => (hinv x').symm)).mfderiv.symm.trans mfderiv_id
    exact DFunLike.congr_fun hc w
  rw [(hR.prodMk hπ).mfderiv]
  change Bijective (R.prod (P.restrictScalars ℝ))
  have hinj : Injective fun w => R (I w) := fun w w' h => by
    rw [← hEI w, ← hEI w']
    exact congrArg E h
  have hsurjRI : Surjective fun w => R (I w) :=
    LinearMap.surjective_of_injective (f := (R.comp (I.restrictScalars ℝ)).toLinearMap) hinj
  have hsurj : Surjective (R.prod (P.restrictScalars ℝ)) := by
    rintro ⟨a, p⟩
    obtain ⟨v, hv⟩ : ∃ v, P v = p := hP ▸ B.surjective_mfderiv (B.incl b x) p
    obtain ⟨w, hw⟩ := hsurjRI (a - R v)
    simp only at hw
    refine ⟨v + I w, Prod.ext ?_ ?_⟩
    · simp [hw]
    · simp [hv, hPI]
  have hdim : Module.finrank ℝ (Fin (d + 1) → ℂ) = Module.finrank ℝ (ℂ × (Fin d → ℂ)) := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    ring
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj, hsurj⟩

/-- The inverse of the retraction and the projection together is smooth where they have
bijective differential. -/
theorem contMDiffOn_map_of_bijective_mfderiv (B : BallFamilyData g n d) {C : StableNodalCurve g n}
    {ρ : B.total → C.carrier} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (hρ : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) ∞ ρ (B.proj ⁻¹' U))
    {T : C.carrier × (Fin d → ℂ) → B.total}
    (hπT : ∀ x, ∀ b ∈ U, B.proj (T (x, b)) = b) (hρT : ∀ x, ∀ b ∈ U, ρ (T (x, b)) = x)
    (hTρ : ∀ y, B.proj y ∈ U → T (ρ y, B.proj y) = y)
    (hbij : ∀ y, B.proj y ∈ U → Bijective (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ)
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ)) (fun y => (ρ y, B.proj y)) y)) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ T (univ ×ˢ U) := by
  rintro ⟨x, b⟩ ⟨-, hb⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = T (x, b) := ⟨_, rfl⟩
  have hy₀U : B.proj y₀ ∈ U := by rwa [hy₀, hπT x b hb]
  have hW : IsOpen (B.proj ⁻¹' U) := hU.preimage B.mdifferentiable_proj.continuous
  have hπ : ContMDiff 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ B.proj :=
    contMDiffOn_univ.1
      (contMDiffOn_real_of_mdifferentiableOn isOpen_univ B.mdifferentiable_proj.mdifferentiableOn)
  obtain ⟨Φ, hΦ, hΦe⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (n := ∞) (f := fun y => (ρ y, B.proj y)) (I := 𝓘(ℝ, Fin (d + 1) → ℂ))
    (J := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ)) (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hW.mem_nhds hy₀U) fun y hy =>
      (hρ.contMDiffAt (hW.mem_nhds hy)).prodMk (hπ y)) (hbij y₀ hy₀U)
  have hq : Φ y₀ = (x, b) := by
    refine (hΦe hΦ).symm.trans ?_
    change (ρ y₀, B.proj y₀) = (x, b)
    rw [hy₀, hρT x b hb, hπT x b hb]
  have hxt : (x, b) ∈ Φ.target := hq ▸ Φ.map_source hΦ
  have hsmooth : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Φ.symm
      (x, b) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hxt)
  refine (hsmooth.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hev : ∀ᶠ q in 𝓝 (x, b), q ∈ Φ.target ∧ q.2 ∈ U :=
    (Φ.open_target.eventually_mem hxt).and ((hU.preimage continuous_snd).eventually_mem hb)
  filter_upwards [hev] with q hq'
  have hs : Φ.symm q ∈ Φ.source := Φ.map_target hq'.1
  have h' : (ρ (Φ.symm q), B.proj (Φ.symm q)) = q := (hΦe hs).trans (Φ.right_inv hq'.1)
  have h2 : B.proj (Φ.symm q) = q.2 := congrArg Prod.snd h'
  exact (congrArg T h'.symm).trans (hTρ _ (h2.symm ▸ hq'.2))

/-- **A ball family is smoothly trivial near each fibre.** -/
theorem BallFamilyData.exists_fibreTrivialisation (B : BallFamilyData g n d) (b₀ : BallBase d) :
    Nonempty (FibreTrivialisation B b₀) := by
  classical
  obtain ⟨R, hR, hR1⟩ : ∃ R > (0 : ℝ), closedBall (b₀ : Fin d → ℂ) R ⊆ ball 0 1 :=
    nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds b₀.2)
  have hR' : ball (b₀ : Fin d → ℂ) R ⊆ ball 0 1 := ball_subset_closedBall.trans hR1
  have : ∀ b, CompactSpace (B.curve b).carrier := fun b => (B.curve b).compactSpace
  have : ∀ b, Nonempty (B.curve b).carrier := fun b =>
    (B.curve b).connected.toNonempty.elim fun z => ⟨z.out⟩
  have hsi : Injective fun j => B.sect j b₀ := fun j k h =>
    (B.curve b₀).injective_mark ((B.isFibre_incl b₀).2.1
      (((B.isFibre_incl b₀).2.2.2.2 j).trans (h.trans ((B.isFibre_incl b₀).2.2.2.2 k).symm)))
  obtain ⟨δ, hδ, ρ, hρ, hρ₀, hρs, hρε⟩ := exists_trivialisation (π := B.proj) (s := B.sect)
    (pt := fun b : BallBase d => (b : Fin d → ℂ)) (i := B.incl)
    (q := fun b => (B.curve b).mark) hR B.mdifferentiable_proj (by simp)
    (fun x _ => B.surjective_mfderiv x) (B.isCompact_preimage _ (isCompact_closedBall _ _) hR1)
    (fun j => ⟨(B.isSection_sect j).1.mono hR', fun b hb => (B.isSection_sect j).2 b (hR' hb)⟩)
    hsi B.isFibre_incl (b₁ := b₀) rfl
  obtain ⟨δ', hδ', he⟩ := hρε 1 one_pos
  obtain ⟨U, rfl⟩ : ∃ U, U = ball (b₀ : Fin d → ℂ) (min (min δ δ') R) := ⟨_, rfl⟩
  have hUδ : ball (b₀ : Fin d → ℂ) (min (min δ δ') R) ⊆ ball (b₀ : Fin d → ℂ) δ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hU1 : ball (b₀ : Fin d → ℂ) (min (min δ δ') R) ⊆ ball 0 1 :=
    (ball_subset_ball (min_le_right _ _)).trans hR'
  choose e hee hec _ using fun (b : Fin d → ℂ)
      (hb : b ∈ ball (b₀ : Fin d → ℂ) (min (min δ δ') R)) =>
    he ⟨b, hU1 hb⟩ (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hb)
  obtain ⟨T, hT⟩ : ∃ T : (B.curve b₀).carrier × (Fin d → ℂ) → B.total, ∀ x b,
      ∀ hb : b ∈ ball (b₀ : Fin d → ℂ) (min (min δ δ') R),
        T (x, b) = B.incl ⟨b, hU1 hb⟩ ((e b hb).symm x) :=
    ⟨fun p => if h : p.2 ∈ ball (b₀ : Fin d → ℂ) (min (min δ δ') R) then
        B.incl ⟨p.2, hU1 h⟩ ((e p.2 h).symm p.1) else B.incl b₀ p.1,
      fun x b hb => dif_pos hb⟩
  have hπT : ∀ x, ∀ b ∈ ball (b₀ : Fin d → ℂ) (min (min δ δ') R), B.proj (T (x, b)) = b :=
    fun x b hb => by
      rw [hT x b hb]
      exact (B.isFibre_incl ⟨b, hU1 hb⟩).2.2.2.1.subset (mem_range_self _)
  have hρT : ∀ x, ∀ b ∈ ball (b₀ : Fin d → ℂ) (min (min δ δ') R), ρ (T (x, b)) = x :=
    fun x b hb => by
      rw [hT x b hb, ← hee b hb, Homeomorph.apply_symm_apply]
  have hTρ : ∀ y, B.proj y ∈ ball (b₀ : Fin d → ℂ) (min (min δ δ') R) →
      T (ρ y, B.proj y) = y := fun y hy => by
    obtain ⟨x, hx⟩ := (B.isFibre_incl ⟨B.proj y, hU1 hy⟩).2.2.2.1.superset
      (mem_singleton_iff.2 rfl : y ∈ B.proj ⁻¹' {B.proj y})
    rw [hT _ _ hy]
    refine (congrArg _ ?_).trans hx
    rw [Homeomorph.symm_apply_eq, hee _ hy, hx]
  have hbij : ∀ y, B.proj y ∈ ball (b₀ : Fin d → ℂ) (min (min δ δ') R) →
      Bijective (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ))
        (fun y => (ρ y, B.proj y)) y) := fun y hy => by
    have key : ∀ b (hb : b ∈ ball (b₀ : Fin d → ℂ) (min (min δ δ') R)),
        ∀ x : (B.curve ⟨b, hU1 hb⟩).carrier, Bijective (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ)
          (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ)) (fun y => (ρ y, B.proj y))
            (B.incl ⟨b, hU1 hb⟩ x)) := fun b hb x =>
      bijective_mfderiv_prodMk_proj B
        ((hρ.contMDiffAt ((isOpen_ball.preimage B.mdifferentiable_proj.continuous).mem_nhds
          (show B.proj (B.incl ⟨b, hU1 hb⟩ x) ∈ ball (b₀ : Fin d → ℂ) δ by
            rw [(B.isFibre_incl ⟨b, hU1 hb⟩).2.2.2.1.subset (mem_range_self x)]
            exact hUδ hb))).mdifferentiableAt (by simp))
        ((hec b hb).mdifferentiable one_ne_zero _)
        fun x' => by rw [← hee b hb, Homeomorph.symm_apply_apply]
    obtain ⟨x, hx⟩ := (B.isFibre_incl ⟨B.proj y, hU1 hy⟩).2.2.2.1.superset
      (mem_singleton_iff.2 rfl : y ∈ B.proj ⁻¹' {B.proj y})
    exact hx ▸ key _ hy x
  refine ⟨⟨_, T, ρ, isOpen_ball, (convex_ball _ _).isPreconnected,
    mem_ball_self (lt_min (lt_min hδ hδ') hR), hU1,
    contMDiffOn_map_of_bijective_mfderiv B isOpen_ball (hρ.mono (preimage_mono hUδ)) hπT hρT hTρ
      hbij, hρ.mono (preimage_mono hUδ), hπT, hρT, hTρ, fun x => ?_, fun j b hb => ?_⟩⟩
  · have hb₀ : (b₀ : Fin d → ℂ) ∈ ball (b₀ : Fin d → ℂ) (min (min δ δ') R) :=
      mem_ball_self (lt_min (lt_min hδ hδ') hR)
    rw [hT x _ hb₀]
    congr 1
    rw [Homeomorph.symm_apply_eq, hee _ hb₀]
    exact (hρ₀ x).symm
  · have h := hρs ⟨b, hU1 hb⟩ (hUδ hb) j
    rw [← hee b hb] at h
    rw [hT _ _ hb, ← h, Homeomorph.symm_apply_apply]
    exact (B.isFibre_incl ⟨b, hU1 hb⟩).2.2.2.2 j

end StableMappingClass.Recon
