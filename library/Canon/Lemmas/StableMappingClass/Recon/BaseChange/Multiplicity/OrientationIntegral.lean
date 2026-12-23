/-
The integral over the product of two connected compact orbifolds is the cross product of the
integrals.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.LiftedBall
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Orientation
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas
import Canon.Lemmas.StableMappingClass.Recon.Detection.StratumClass

/-!
# The integral of a product

For connected compact orbifold atlases the functional of the cross product of the fundamental
cycles is a multiple of the integral of the product atlas.  The multiple is one: the product of
two point classes is, up to a coboundary, a point class of the product, and by the orientation of
the product of two balls its value on a positive simplex is the product of the values.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.integral_prod`: the two functionals agree.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.integral_prod_cross`: cross products integrate to
  the product of the integrals.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology Metric
open ModuliIntersectionData (IsAffineSimplex IsPositiveSimplexAtZero CountsPoint)
open StableMappingClass.Recon

universe u

noncomputable section

namespace StableMappingClass.Moduli.IsOrbifoldAtlas

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {d d' : ℕ} {weight : X → ℕ}
  {chart : X → OrbifoldChart d X} {weight' : Y → ℕ} {chart' : Y → OrbifoldChart d' Y}

/-- A connected orbifold of dimension zero is a point. -/
theorem subsingleton_of_dim_zero [T1Space Y] [ConnectedSpace Y] {w : Y → ℕ}
    {c : Y → OrbifoldChart 0 Y} (h : IsOrbifoldAtlas w c) : Subsingleton Y := by
  refine ⟨fun x y => ?_⟩
  have htarget : (c x).target = {x} := by
    ext z
    refine ⟨?_, fun hz => ⟨0, (c x).zero_mem, (h.apply_zero x).trans hz.symm⟩⟩
    rintro ⟨v, -, rfl⟩
    rw [Subsingleton.elim v 0, mem_singleton_iff, h.apply_zero]
  have hx : ({x} : Set Y) = univ := IsClopen.eq_univ
    ⟨isClosed_singleton, htarget ▸ (c x).isOpen_target⟩ (singleton_nonempty x)
  exact (mem_singleton_iff.1 (hx.symm ▸ mem_univ y : y ∈ ({x} : Set Y))).symm

variable [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]

/-- **A point class** at the centre of an embedded ball: value `1` on a positive simplex. -/
theorem exists_pointCocycle_connected [ConnectedSpace Y] (h : IsOrbifoldAtlas weight' chart')
    {ψ : ball (0 : Fin d' → ℂ) 1 → Y} (hψ : IsOpenEmbedding ψ)
    {p : Fin (2 * d' + 1) → (Fin d' → ℂ)} (hp : IsPositiveSimplexAtZero p)
    {s : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2 * d'⦌} (hs : IsAffineSimplex ψ p s) :
    ∃ u : singularCocyclesB ℂ Y ℂ (2 * d'),
      u.1 ∈ relativeCochains ℂ Y ℂ {ψ (ballZero d')}ᶜ (2 * d') ∧ u.1 s = 1 := by
  rcases eq_or_ne d' 0 with rfl | hd
  · have := h.subsingleton_of_dim_zero
    exact ⟨constantCocycle ℂ Y (1 : ℂ), mem_relativeCochains_iff_forall.2 fun τ hτ =>
      absurd (Subsingleton.elim _ _) (hτ (stdSimplex.vertex 0)), rfl⟩
  · exact h.exists_pointCocycle hd hψ hp hs

/-- On a point the integral of one is the inverse of the weight. -/
theorem integral_one_mul_weight [ConnectedSpace Y] {w : Y → ℕ} {c : Y → OrbifoldChart 0 Y}
    (h : IsOrbifoldAtlas w c) (y : Y) : h.integral 1 * w y = 1 := by
  have := h.subsingleton_of_dim_zero
  obtain ⟨φ, hφ, -, f, hf, hfs, hfe⟩ := h.exists_liftedBall isOpen_univ univ_nonempty
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero 0
  obtain ⟨s, hs⟩ := exists_isAffineSimplex hφ.continuous hp
  obtain ⟨u, hu, hu1⟩ := h.exists_pointCocycle_connected hφ hp hs
  have hI := h.countsPoint_integral hφ isOpen_ball (mem_ball_self one_pos) Subset.rfl hf hfs hfe
    p hp s hs u hu
  rw [hu1, Subsingleton.elim (φ _) y] at hI
  have hone : u = constantCocycle ℂ Y (1 : ℂ) := Subtype.ext (funext fun σ => by
    rw [show σ = s from SingularSimplex.ext_toMap fun t => Subsingleton.elim _ _]
    exact hu1)
  rw [hone] at hI
  exact hI

/-- The integral of a product of two points. -/
theorem integral_prod_of_dim_zero [ConnectedSpace X] [ConnectedSpace Y] {w : X → ℕ}
    {c : X → OrbifoldChart 0 X} {w' : Y → ℕ} {c' : Y → OrbifoldChart 0 Y}
    (h : IsOrbifoldAtlas w c) (h' : IsOrbifoldAtlas w' c') :
    (h.prod h').integral = h.crossIntegral h' := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  refine DirectSum.linearMap_ext ℂ fun l => LinearMap.ext fun a => ?_
  change (h.prod h').integral (ComplexCohomology.of l a) =
    h.crossIntegral h' (ComplexCohomology.of l a)
  by_cases hl : l = 0
  · subst hl
    obtain ⟨t, ht⟩ := (h.prod h').exists_eq_smul_one a
    have h1 := h.crossIntegral_cross h' 1 1
    rw [map_one, map_one, one_mul] at h1
    have hxy : ((w x * w' y : ℕ) : ℂ) ≠ 0 := fun h0 => by
      have := (h.prod h').integral_one_mul_weight (x, y)
      simp [h0] at this
    rw [ht, map_smul, map_smul, h1, mul_right_cancel₀ hxy
      ((h.prod h').integral_one_mul_weight (x, y) |>.trans (by
        rw [Nat.cast_mul, mul_mul_mul_comm, h.integral_one_mul_weight,
          h'.integral_one_mul_weight, one_mul]))]
  · rw [(h.prod h').integral_of_ne (by simpa using hl), crossIntegral, LinearMap.smul_apply,
      evalCycle_of_ne _ _ (by simpa using hl), smul_zero]

/-- **The product of two lifted balls** counts points with the product of the weights. -/
theorem countsPoint_prod_liftedBall (h : IsOrbifoldAtlas weight chart)
    (h' : IsOrbifoldAtlas weight' chart') {φ : C(ball (0 : Fin d → ℂ) 1, X)}
    (hφ : IsOpenEmbedding φ) {ψ : C(ball (0 : Fin d' → ℂ) 1, Y)} (hψ : IsOpenEmbedding ψ)
    {f : (Fin d → ℂ) → (Fin d → ℂ)} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hfs : MapsTo f (ball 0 1) (chart (φ (ballZero d))).source)
    (hfe : ∀ w hw, (chart (φ (ballZero d))).toFun (f w) = φ ⟨w, hw⟩)
    {g : (Fin d' → ℂ) → (Fin d' → ℂ)} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hgs : MapsTo g (ball 0 1) (chart' (ψ (ballZero d'))).source)
    (hge : ∀ w hw, (chart' (ψ (ballZero d'))).toFun (g w) = ψ ⟨w, hw⟩) :
    IsOpenEmbedding ((φ.comp (ballFst d d')).prodMk (ψ.comp (ballSnd d d'))) ∧
      ((φ.comp (ballFst d d')).prodMk (ψ.comp (ballSnd d d'))) (ballZero (d + d')) =
        (φ (ballZero d), ψ (ballZero d')) ∧
      CountsPoint ((φ.comp (ballFst d d')).prodMk (ψ.comp (ballSnd d d')))
        (weight (φ (ballZero d)) * weight' (ψ (ballZero d'))) (h.prod h').integral := by
  let Φ : C(ball (0 : Fin (d + d') → ℂ) 1, X × Y) :=
    (φ.comp (ballFst d d')).prodMk (ψ.comp (ballSnd d d'))
  let e : ball (0 : Fin (d + d') → ℂ) 1 ≃ₜ ball (0 : Fin d → ℂ) 1 × ball (0 : Fin d' → ℂ) 1 :=
    { toFun := fun w => (ballFst d d' w, ballSnd d d' w)
      invFun := ballPair d d'
      left_inv := fun w => Subtype.ext ((splitCoord d d').symm_apply_apply w.1)
      right_inv := fun w => Prod.ext (ballFst_ballPair w) (ballSnd_ballPair w)
      continuous_toFun := by fun_prop
      continuous_invFun := (ballPair d d').continuous }
  have hΦ : IsOpenEmbedding Φ := (hφ.prodMap hψ).comp e.isOpenEmbedding
  have hΦ0 : Φ (ballZero (d + d')) = (φ (ballZero d), ψ (ballZero d')) := by
    refine Prod.ext (congrArg φ (Subtype.ext ?_)) (congrArg ψ (Subtype.ext ?_)) <;>
      simp [ballFst, ballSnd]
  -- the lift into the chart of the product
  let F : (Fin (d + d') → ℂ) → (Fin (d + d') → ℂ) := fun w =>
    (splitCoord d d').symm (f (splitCoord d d' w).1, g (splitCoord d d' w).2)
  have hsplit : ∀ w ∈ ball (0 : Fin (d + d') → ℂ) 1,
      (splitCoord d d' w).1 ∈ ball 0 1 ∧ (splitCoord d d' w).2 ∈ ball 0 1 := fun w hw =>
    ⟨(ballFst d d' ⟨w, hw⟩).2, (ballSnd d d' ⟨w, hw⟩).2⟩
  have hF : DifferentiableOn ℂ F (ball 0 1) := by
    refine (splitCoord d d').symm.differentiable.comp_differentiableOn ?_
    exact (hf.comp (splitCoord d d').differentiable.fst.differentiableOn fun w hw =>
      (hsplit w hw).1).prodMk
        (hg.comp (splitCoord d d').differentiable.snd.differentiableOn fun w hw => (hsplit w hw).2)
  have hcount : CountsPoint Φ (weight (φ (ballZero d)) * weight' (ψ (ballZero d')))
      (h.prod h').integral := by
    have := (h.prod h').countsPoint_integral hΦ isOpen_ball (mem_ball_self one_pos) Subset.rfl hF
      (fun w hw => by
        rw [hΦ0]
        exact ⟨by simpa [F] using hfs (hsplit w hw).1, by simpa [F] using hgs (hsplit w hw).2⟩)
      (fun w hw => by
        rw [hΦ0]
        change ((chart (φ (ballZero d))).toFun _, (chart' (ψ (ballZero d'))).toFun _) = _
        simp only [F, ContinuousLinearEquiv.apply_symm_apply]
        exact Prod.ext (hfe _ (hsplit w hw).1) (hge _ (hsplit w hw).2))
    rwa [hΦ0] at this
  exact ⟨hΦ, hΦ0, hcount⟩

/-- A count read on an affine simplex, in the degree of the simplices. -/
theorem exists_simplex_value_of_countsPoint {W : Type u} [TopologicalSpace W] {e N c : ℕ}
    (he : N = 2 * e) {Φ : C(ball (0 : Fin e → ℂ) 1, W)} {J : ComplexCohomology W →ₗ[ℂ] ℂ}
    (hcount : CountsPoint Φ c J) {pn : Fin (2 * e + 1) → (Fin e → ℂ)}
    (hpn : IsPositiveSimplexAtZero pn) (Z : singularCocyclesB ℂ W ℂ N)
    (hZ : IsVanishingOn Z.1 ({Φ (ballZero e)}ᶜ : Set W)) :
    ∃ sn : (TopCat.toSSet.obj (TopCat.of (ball (0 : Fin e → ℂ) 1))) _⦋N⦌,
      (∀ t, (SingularSimplex.toMap sn t : Fin e → ℂ) =
        SingularSimplex.affine (pn ∘ Fin.cast (by omega)) t) ∧
      J (ComplexCohomology.of N (Submodule.Quotient.mk Z)) * (c : ℂ) =
        singularCochainTransport ℂ Φ N Z.1 sn := by
  subst he
  obtain ⟨sn, hsn⟩ := exists_isAffineSimplex
    (continuous_id (X := ball (0 : Fin (e) → ℂ) 1)) hpn
  refine ⟨sn, fun t => ?_, hcount pn hpn _ (fun w hw => ?_) Z
    (mem_relativeCochains_iff_isVanishingOn.2 hZ)⟩
  · exact congrArg Subtype.val
      (toMap_eq_of_isAffineSimplex hsn (fun w => ⟨_, affine_mem_ball hpn.1 id w⟩)
        (fun w => rfl) t)
  · exact (DFunLike.congr_fun (SingularSimplex.toMap_ofMap _) w).trans (congrArg Φ (hsn w hw))

/-- **The integral of a product** is the functional of the cross product. -/
theorem integral_prod [ConnectedSpace X] [ConnectedSpace Y] (h : IsOrbifoldAtlas weight chart)
    (h' : IsOrbifoldAtlas weight' chart') :
    (h.prod h').integral = h.crossIntegral h' := by
  classical
  by_cases hd : d + d' = 0
  · -- two points
    obtain rfl : d = 0 := by omega
    obtain rfl : d' = 0 := by omega
    exact h.integral_prod_of_dim_zero h'
  obtain ⟨r, hr⟩ := h.exists_crossIntegral_eq_smul h' hd
  suffices hone : ∃ (a : ComplexCohomology X) (b : ComplexCohomology Y),
      (h.prod h').integral (pullFst (Y := Y) a * pullSnd (X := X) b) =
        h.integral a * h'.integral b ∧ h.integral a * h'.integral b ≠ 0 by
    obtain ⟨a, b, hab, hne⟩ := hone
    have := h.crossIntegral_cross h' a b
    rw [hr, LinearMap.smul_apply, hab, smul_eq_mul, mul_eq_right₀ hne] at this
    rw [hr, this, one_smul]
  -- lifted balls and their point classes
  obtain ⟨φ, hφ, -, f, hf, hfs, hfe⟩ := h.exists_liftedBall isOpen_univ univ_nonempty
  obtain ⟨ψ, hψ, -, g, hg, hgs, hge⟩ := h'.exists_liftedBall isOpen_univ univ_nonempty
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero d
  obtain ⟨q, hq⟩ := exists_isPositiveSimplexAtZero d'
  obtain ⟨sa, hsa⟩ := exists_isAffineSimplex
    (continuous_id (X := ball (0 : Fin d → ℂ) 1)) hp
  obtain ⟨sb, hsb⟩ := exists_isAffineSimplex
    (continuous_id (X := ball (0 : Fin d' → ℂ) 1)) hq
  set φ' : C(ball (0 : Fin d → ℂ) 1, X) := ⟨φ, hφ.continuous⟩
  set ψ' : C(ball (0 : Fin d' → ℂ) 1, Y) := ⟨ψ, hψ.continuous⟩
  have hsa' : IsAffineSimplex φ p
      (SingularSimplex.ofMap (φ'.comp (SingularSimplex.toMap sa))) := fun w hw =>
    (DFunLike.congr_fun (SingularSimplex.toMap_ofMap _) w).trans (congrArg φ (hsa w hw))
  have hsb' : IsAffineSimplex ψ q
      (SingularSimplex.ofMap (ψ'.comp (SingularSimplex.toMap sb))) := fun w hw =>
    (DFunLike.congr_fun (SingularSimplex.toMap_ofMap _) w).trans (congrArg ψ (hsb w hw))
  obtain ⟨u, hu, hu1⟩ := h.exists_pointCocycle_connected hφ hp hsa'
  obtain ⟨v, hv, hv1⟩ := h'.exists_pointCocycle_connected hψ hq hsb'
  have hIu := h.countsPoint_integral hφ isOpen_ball (mem_ball_self one_pos) Subset.rfl hf hfs hfe
    p hp _ hsa' u hu
  have hIv := h'.countsPoint_integral hψ isOpen_ball (mem_ball_self one_pos) Subset.rfl hg hgs hge
    q hq _ hsb' v hv
  rw [hu1] at hIu
  rw [hv1] at hIv
  -- the product of the balls
  set fst : C(X × Y, X) := ⟨Prod.fst, continuous_fst⟩
  set snd : C(X × Y, Y) := ⟨Prod.snd, continuous_snd⟩
  let Φ : C(ball (0 : Fin (d + d') → ℂ) 1, X × Y) :=
    (φ'.comp (ballFst d d')).prodMk (ψ'.comp (ballSnd d d'))
  obtain ⟨hΦ, hΦ0, hcount⟩ :=
    h.countsPoint_prod_liftedBall h' (φ := φ') hφ (ψ := ψ') hψ hf hfs hfe hg hgs hge
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = 2 * (d + d') := ⟨2 * (d + d') - 1, by omega⟩
  -- the product of the classes, corrected to vanish off the point
  obtain ⟨W, hW, hWmul⟩ := exists_of_mul_of_mk (show 2 * d + 2 * d' = k + 1 by omega)
    (singularCocycleMap ℂ ℂ (2 * d) fst u) (singularCocycleMap ℂ ℂ (2 * d') snd v)
  have huv := mem_relativeCochains_iff_isVanishingOn.1 hu
  have hvv := mem_relativeCochains_iff_isVanishingOn.1 hv
  obtain ⟨ζ, hζ₁, hζ₂, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := ℂ)
    (U := fst ⁻¹' {φ (ballZero d)}ᶜ) (V := snd ⁻¹' {ψ (ballZero d')}ᶜ)
    (isClosed_singleton.isOpen_compl.preimage fst.continuous)
    (isClosed_singleton.isOpen_compl.preimage snd.continuous) W.1
    (hW ▸ (huv.singularCochainMap ℂ fst).cochainCupAux_left _ _ _ _)
    (hW ▸ (hvv.singularCochainMap ℂ snd).cochainCupAux_right _ _ _ _)
    (by rw [mem_singularCocycles_iff.1 W.2]; exact isVanishingOn_zero _ _)
  set Z : singularCocyclesB ℂ (X × Y) ℂ (k + 1) :=
    ⟨W.1 - singularCoboundary ℂ (X × Y) ℂ k ζ, mem_singularCocycles_iff.2 (by
      rw [map_sub, mem_singularCocycles_iff.1 W.2, singularCoboundary_singularCoboundary,
        sub_zero])⟩
  have hWZ : (Submodule.Quotient.mk W : singularCohomologyB ℂ (X × Y) ℂ (k + 1)) =
      Submodule.Quotient.mk Z :=
    singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ_iff.2
      ⟨ζ, (sub_sub_cancel _ _).symm⟩)
  have hZv : IsVanishingOn Z.1 ({Φ (ballZero (d + d'))}ᶜ : Set (X × Y)) := hζ.mono fun z hz => by
    rw [hΦ0] at hz
    rcases em (z.1 = φ (ballZero d)) with h1 | h1
    · exact Or.inr fun h2 => hz (Prod.ext h1 h2)
    · exact Or.inl h1
  obtain ⟨pn, hpn⟩ := exists_isPositiveSimplexAtZero (d + d')
  -- the value on a positive simplex
  obtain ⟨sn, hsn, hval⟩ := exists_simplex_value_of_countsPoint hk hcount hpn Z hZv
  -- pulled back to the balls
  have hcomp₁ : fst.comp Φ = φ'.comp (ballFst d d') := rfl
  have hcomp₂ : snd.comp Φ = ψ'.comp (ballSnd d d') := rfl
  have hT : IsRelCocycleOn (ballFst d d' ⁻¹' {ballZero d}) univ
      (singularCochainTransport ℂ (fst.comp Φ) (2 * d) u.1) := by
    refine ⟨(Recon.isVanishingOn_transport (fst.comp Φ) huv).mono fun w hw h1 =>
      hw.2 (hφ.injective h1),
      isVanishingOn_univ_iff.2 ?_⟩
    rw [← singularCochainTransport_singularCoboundary, mem_singularCocycles_iff.1 u.2, map_zero]
  have hτ : IsRelCocycleOn {ballZero d'} univ
      (singularCochainTransport ℂ ψ' (2 * d') v.1) := by
    refine ⟨(Recon.isVanishingOn_transport ψ' hvv).mono fun w hw h1 => hw.2 (hψ.injective h1),
      isVanishingOn_univ_iff.2 ?_⟩
    rw [← singularCochainTransport_singularCoboundary, mem_singularCocycles_iff.1 v.2, map_zero]
  have hZΦ : singularCochainTransport ℂ Φ (k + 1) Z.1 =
      cochainCupAux (LinearMap.mul ℂ ℂ) (2 * d) (2 * d') (k + 1)
        (singularCochainTransport ℂ (fst.comp Φ) (2 * d) u.1)
        (singularCochainMap ℂ ℂ (2 * d') (ballSnd d d')
          (singularCochainTransport ℂ ψ' (2 * d') v.1)) -
      singularCoboundary ℂ _ ℂ k (singularCochainTransport ℂ Φ k ζ) := by
    rw [← singularCochainTransport_eq_map, singularCochainTransport_comp, ← hcomp₂,
      ← singularCochainTransport_comp Φ snd, ← singularCochainTransport_comp Φ fst,
      ← singularCochainTransport_cochainCupAux, ← singularCochainTransport_singularCoboundary,
      ← map_sub, singularCochainTransport_eq_map fst, singularCochainTransport_eq_map snd]
    exact congrArg (fun c => singularCochainTransport ℂ Φ (k + 1) (c - _)) hW
  have hone := value_cup_eq_mul hk hT hτ
    ((Recon.isVanishingOn_transport Φ hζ₁).mono fun w hw h1 => hw (hφ.injective h1))
    ((Recon.isVanishingOn_transport Φ hζ₂).mono fun w hw h1 => hw (hψ.injective h1))
    (by rw [← hZΦ]; exact (Recon.isVanishingOn_transport Φ hZv).mono fun w hw h1 =>
      hw (hΦ.injective h1))
    hp hsa hq hsb hpn hsn
  have hslice : (fst.comp Φ).comp (ballSlice d d') = φ' := by
    rw [hcomp₁]
    exact ContinuousMap.ext fun w => congrArg φ (ballFst_ballPair (w, ballZero d'))
  rw [← hZΦ, ← singularCochainTransport_eq_map, singularCochainTransport_comp, hslice] at hone
  rw [hone, show singularCochainTransport ℂ φ' (2 * d) u.1 sa = 1 from hu1,
    show singularCochainTransport ℂ ψ' (2 * d') v.1 sb = 1 from hv1, one_mul] at hval
  refine ⟨ComplexCohomology.of (2 * d) (Submodule.Quotient.mk u),
    ComplexCohomology.of (2 * d') (Submodule.Quotient.mk v), ?_, mul_ne_zero
      (left_ne_zero_of_mul_eq_one hIu) (left_ne_zero_of_mul_eq_one hIv)⟩
  have hpull : pullFst (Y := Y) (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk u)) *
      pullSnd (X := X) (ComplexCohomology.of (2 * d') (Submodule.Quotient.mk v)) =
      ComplexCohomology.of (k + 1) (Submodule.Quotient.mk Z) := by
    rw [← hWZ, ← hWmul]
    exact congrArg₂ (· * ·) (singularCohomologyRingMap_of ℂ fst _ _)
      (singularCohomologyRingMap_of ℂ snd _ _)
  rw [hpull]
  refine mul_right_cancel₀ (b := ((weight (φ (ballZero d)) * weight' (ψ (ballZero d')) : ℕ) : ℂ))
    (Nat.cast_ne_zero.2 (mul_ne_zero ?_ ?_)) (hval.trans ?_)
  · exact fun h0 => by simp [h0] at hIu
  · exact fun h0 => by simp [h0] at hIv
  · rw [Nat.cast_mul, mul_mul_mul_comm, hIu, hIv, one_mul]

/-- **Cross products integrate to the product of the integrals.** -/
theorem integral_prod_cross [ConnectedSpace X] [ConnectedSpace Y]
    (h : IsOrbifoldAtlas weight chart) (h' : IsOrbifoldAtlas weight' chart')
    (a : ComplexCohomology X) (b : ComplexCohomology Y) :
    (h.prod h').integral (pullFst (Y := Y) a * pullSnd (X := X) b) =
      h.integral a * h'.integral b := by
  rw [h.integral_prod h', crossIntegral_cross]

end StableMappingClass.Moduli.IsOrbifoldAtlas
