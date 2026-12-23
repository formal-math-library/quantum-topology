import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.BaseEmbedding.BaseOrientation
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.BaseEmbedding.Model
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.BaseEmbedding.TorusDiscs
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Twist
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension

/-!
# The standard surface as a sphere with tori

For any disjoint round discs in the plane, any disc in the torus and any disjoint positive discs
in the standard surface of genus `g`, the sphere less the last `g` discs and `g` copies of the
torus less the disc are embedded in the surface: they cover it, meet in the given parametrised
circles, and carry the first discs to the given ones.

## Main results

* `Canon.exists_baseEmbedding`: the embeddings.
-/

noncomputable section

open Set Metric Filter Topology Function OnePoint
open scoped ComplexConjugate

namespace Canon

open BaseEmbedding

/-- The image of the open unit disc under a scaling and a translation of the plane. -/
private theorem coe_image_ball (a : ℂ) {r : ℝ} (hr : 0 < r) :
    (fun w : ℂ => ((a + r * w : ℂ) : OnePoint ℂ)) '' ball 0 1 = (↑) '' ball a r := by
  rw [← image_image (fun z : ℂ => (z : OnePoint ℂ)) (fun w : ℂ => a + r * w)]
  congr 1
  ext u
  simp only [mem_image, mem_ball_iff_norm, sub_zero]
  refine ⟨?_, fun hu => ⟨(u - a) / r, ?_, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_lt_iff_lt_one_right hr).2 hw
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (div_lt_one hr).2 hu
  · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel]

/-- The standard surface of genus `g` is the sphere less the last `g` of given discs with a copy of
the torus less a given disc in each, the first discs going to given positive discs. -/
theorem exists_baseEmbedding {g m : ℕ} (y : Fin (m + g) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : Pairwise fun i j => Disjoint (closedBall (y i) ρ) (closedBall (y j) ρ))
    {d : ℂ → Torus} (hdc : ContinuousOn d (closedBall 0 2)) (hdi : InjOn d (closedBall 0 2))
    {c : Fin m → ℂ → (StandardCollar.surface g).carrier}
    (hc : ∀ i, IsPositiveDiscChart (StandardCollar.surface g) (c i))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    let P : Set (OnePoint ℂ) := (⋃ j : Fin g, (↑) '' ball (y (Fin.natAdd m j)) ρ)ᶜ
    let T : Set Torus := (d '' ball 0 1)ᶜ
    ∃ (e : OnePoint ℂ → (StandardCollar.surface g).carrier)
      (f : Fin g → Torus → (StandardCollar.surface g).carrier),
      ContinuousOn e P ∧ InjOn e P ∧ (∀ j, ContinuousOn (f j) T ∧ InjOn (f j) T) ∧
      (∀ j, ∀ z : Circle, f j (d z) = e ↑(y (Fin.natAdd m j) + ρ * z)) ∧
      (∀ i, ∀ x ∈ closedBall (0 : ℂ) 1, e ↑(y (Fin.castAdd g i) + ρ * x) = c i x) ∧
      (e '' P ∪ ⋃ j, f j '' T) = univ ∧
      (∀ j, ∀ p ∈ P, ∀ t ∈ T, e p = f j t → t ∈ d '' sphere 0 1) ∧
      (Pairwise fun i j => Disjoint (f i '' T) (f j '' T)) := by
  intro P T
  let S := StandardCollar.surface g
  have : ConnectedSpace S.carrier := (inferInstance : ConnectedSpace (HandlebodyProfile.Surface g))
  have hS := S.isClosedTopologicalManifold_two
  obtain ⟨o, ho⟩ := S.exists_surfaceOrientation
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Bool → OnePoint ℂ → S.carrier, IsHalfDouble g Φ :=
    exists_isHalfDouble g
  obtain ⟨d₀, e₀, f₀, α, hd₀c, hd₀i, he₀c, he₀i, hf₀, hα, hcov, hmeet, hdisj⟩ :=
    hΦ.exists_pieces
  -- choose the orientation of the sphere part
  set V : Set ℂ := {z | z.re < -1}
  have hVo : IsOpen V := isOpen_lt Complex.continuous_re continuous_const
  have hVc : IsPreconnected V := (convex_halfSpace_re_lt (-1)).isPreconnected
  have hVP : ∀ z ∈ V, (z : OnePoint ℂ) ∈ outerPart g := fun z hz => by
    rw [coe_mem_outerPart_iff]
    intro k
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have hz : z.re < -1 := hz
    rw [Complex.sub_re, Complex.natCast_re, le_abs]
    right
    have : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h2V : (-2 : ℂ) ∈ V := show (-2 : ℂ).re < -1 by norm_num
  obtain ⟨κ, ι, hκP, hκι, hκpos⟩ : ∃ (κ : OnePoint ℂ ≃ₜ OnePoint ℂ) (ι : Circle ≃ₜ Circle),
      (∀ p, κ p ∈ outerPart g ↔ p ∈ outerPart g) ∧
      (∀ (k : Fin g) (z : Circle), κ ((((k : ℕ) : ℂ) + (2 / 5 : ℝ) * z : ℂ)) =
        ((((k : ℕ) : ℂ) + (2 / 5 : ℝ) * ι z : ℂ) : OnePoint ℂ)) ∧
      o.IsPositiveAt (fun z : ℂ => e₀ (κ z)) (-2) := by
    rcases SurfaceOrientation.isPositiveAt_or_comp_conj (o := o) hS.interior_eq_univ
      (h := fun z : ℂ => e₀ z) (hVo.mem_nhds h2V)
      (he₀c.comp continuous_coe.continuousOn hVP)
      (he₀i.comp coe_injective.injOn hVP) with h | h
    · exact ⟨Homeomorph.refl _, Homeomorph.refl _, fun _ => Iff.rfl, fun _ _ => rfl, h⟩
    · refine ⟨sphereConj, Homeomorph.inv Circle, fun p => ⟨fun hp => ?_, sphereConj_mem_outerPart⟩,
        fun k z => ?_, ?_⟩
      · simpa using sphereConj_mem_outerPart hp
      · simp [map_ofNat, ← Circle.coe_inv_eq_conj]
      · simpa [map_neg, map_ofNat, comp_def] using h
  set e₁ : OnePoint ℂ → S.carrier := fun p => e₀ (κ p)
  have he₁c : ContinuousOn e₁ (outerPart g) :=
    he₀c.comp κ.continuous.continuousOn fun p hp => (hκP p).2 hp
  have he₁i : InjOn e₁ (outerPart g) := he₀i.comp κ.injective.injOn fun p hp => (hκP p).2 hp
  have hpos : ∀ z ∈ V, o.IsPositiveAt (fun z : ℂ => e₁ z) z := fun z hz =>
    SurfaceOrientation.IsPositiveAt.of_isPreconnected hVo hVc
      (he₁c.comp continuous_coe.continuousOn hVP) (he₁i.comp coe_injective.injOn hVP)
      (fun w _ => hS.interior_eq_univ ▸ mem_univ _) h2V hz hκpos
  -- discs in the left half plane
  set N : Fin m → ℂ := fun i => ((-2 * ((i : ℕ) + 1) : ℝ) : ℂ)
  have hNre : ∀ i, (N i).re = -2 * ((i : ℕ) + 1) := fun i => Complex.ofReal_re _
  have hmap : ∀ i, ∀ w ∈ closedBall (0 : ℂ) 2, N i + (1 / 4 : ℝ) * w ∈ V := fun i w hw => by
    have := abs_le.1 ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
    have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    show (N i + _).re < -1
    rw [Complex.add_re, hNre, Complex.re_ofReal_mul]
    linarith
  have hNsep : ∀ i j : Fin m, i ≠ j → 2 ≤ ‖N i - N j‖ := fun i j hij => by
    have : ((j : ℕ) : ℤ) - (i : ℕ) ≠ 0 := by simpa [sub_eq_zero] using Fin.val_ne_of_ne hij.symm
    have h1 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (i : ℕ)| := by exact_mod_cast Int.one_le_abs this
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, hNre, hNre,
      show -2 * (((i : ℕ) : ℝ) + 1) - -2 * (((j : ℕ) : ℝ) + 1) =
        2 * (((j : ℕ) : ℝ) - (i : ℕ)) by ring,
      abs_mul, abs_two]
    linarith
  let D₁ : StringNet.DiscFamily o (Fin m) :=
    { disc := fun i w => e₁ (((N i + (1 / 4 : ℝ) * w : ℂ) : OnePoint ℂ))
      continuousOn := fun i => he₁c.comp (continuous_coe.comp (by fun_prop)).continuousOn
        fun w hw => hVP _ (hmap i w hw)
      injOn := by
        rintro ⟨i, w⟩ ⟨-, hw⟩ ⟨j, w'⟩ ⟨-, hw'⟩ e
        have h := coe_injective (he₁i (hVP _ (hmap i w hw)) (hVP _ (hmap j w' hw')) e)
        rcases eq_or_ne i j with rfl | hij
        · exact congrArg _ (mul_left_cancel₀ (by norm_num : ((1 / 4 : ℝ) : ℂ) ≠ 0)
            (add_left_cancel h))
        · have h1 := hNsep i j hij
          rw [show N i - N j = ((1 / 4 : ℝ) : ℂ) * (w' - w) by linear_combination h,
            norm_mul, Complex.norm_real] at h1
          norm_num at h1
          linarith [norm_sub_le w' w, mem_closedBall_zero_iff.1 hw, mem_closedBall_zero_iff.1 hw']
      positive := fun i w hw => (hpos _ (hmap i w (ball_subset_closedBall hw))).comp
        (f := fun w : ℂ => N i + (1 / 4 : ℝ) * w)
        ((isPlaneOrientationPreservingAt_affine
          (by norm_num : ((1 / 4 : ℝ) : ℂ) ≠ 0) (N i) w).congr
          (Eventually.of_forall fun z => by ring))
        (by fun_prop) (hVo.mem_nhds (hmap i w (ball_subset_closedBall hw)))
        (he₁c.comp continuous_coe.continuousOn hVP) (he₁i.comp coe_injective.injOn hVP) }
  let D₂ : StringNet.DiscFamily o (Fin m) :=
    { disc := c
      continuousOn := fun i => (hc i).contMDiff.continuous.continuousOn
      injOn := by
        rintro ⟨i, w⟩ - ⟨j, w'⟩ - e
        rcases eq_or_ne i j with rfl | hij
        · exact congrArg _ ((hc i).injective e)
        · exact absurd (mem_range_self (f := c i) w)
            fun h => disjoint_left.1 (hcd hij) h ⟨w', e.symm⟩
      positive := fun i w _ => ho _ (hc i) w }
  obtain ⟨H, -, hH⟩ := StringNet.DiscFamily.exists_isPush_eqOn hS D₁ D₂ fun i => by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  -- the placing of the discs in the sphere
  set z₀ : Fin (m + g) → ℂ := Fin.append N fun k => ((k : ℕ) : ℂ)
  set r₀ : Fin (m + g) → ℝ := Fin.append (fun _ => 1 / 4) fun _ => 2 / 5
  have hr₀ : ∀ a, 0 < r₀ a := Fin.addCases
    (fun i => by simp only [r₀, Fin.append_left]; norm_num)
    (fun k => by simp only [r₀, Fin.append_right]; norm_num)
  have hsep₀ : ∀ a b, a ≠ b → r₀ a + r₀ b < ‖z₀ a - z₀ b‖ := by
    have hmix : ∀ (i : Fin m) (k : Fin g), 1 / 4 + 2 / 5 < ‖((k : ℕ) : ℂ) - N i‖ := fun i k => by
      refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [Complex.sub_re, Complex.natCast_re, hNre]
      have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    intro a
    induction a using Fin.addCases with
    | left i =>
      intro b
      induction b using Fin.addCases with
      | left j =>
        intro h
        simp only [z₀, r₀, Fin.append_left]
        linarith [hNsep i j fun e => h (by rw [e])]
      | right k =>
        intro _
        simp only [z₀, r₀, Fin.append_left, Fin.append_right]
        rw [norm_sub_rev]
        exact hmix i k
    | right k =>
      intro b
      induction b using Fin.addCases with
      | left i =>
        intro _
        simp only [z₀, r₀, Fin.append_left, Fin.append_right]
        linarith [hmix i k]
      | right l =>
        intro h
        simp only [z₀, r₀, Fin.append_right]
        refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
        have : ((k : ℕ) : ℤ) - (l : ℕ) ≠ 0 := by
          simpa [sub_eq_zero] using Fin.val_ne_of_ne fun e => h (by rw [e])
        have h1 : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (l : ℕ)| := by exact_mod_cast Int.one_le_abs this
        rw [Complex.sub_re, Complex.natCast_re, Complex.natCast_re]
        linarith
  have family : ∀ (z : Fin (m + g) → ℂ) (r : Fin (m + g) → ℝ), (∀ a, 0 < r a) →
      (∀ a b, a ≠ b → r a + r b < ‖z a - z b‖) →
      ∃ D : StringNet.DiscFamily RiemannSphere.orientation (Fin (m + g)),
        ∀ a, EqOn (D.disc a) (fun w : ℂ => ((z a + r a * w : ℂ) : OnePoint ℂ))
          (closedBall 0 1) := by
    intro z r hr hsep
    refine StringNet.DiscFamily.exists_eqOn_of_disjoint
      RiemannSphere.isClosedTopologicalManifold_onePoint.interior_eq_univ
      (fun a => (continuous_coe.comp (by fun_prop)).continuousOn)
      (fun a => (coe_injective.comp fun u v e => mul_left_cancel₀
        (Complex.ofReal_ne_zero.2 (hr a).ne') (add_left_cancel e)).injOn)
      (fun a => ?_) fun a b hab => disjoint_left.2 ?_
    · exact (RiemannSphere.isPositiveAt_coe _).comp (f := fun w : ℂ => z a + r a * w)
        ((isPlaneOrientationPreservingAt_affine (Complex.ofReal_ne_zero.2 (hr a).ne') (z a) 0).congr
          (Eventually.of_forall fun w => by ring))
        (by fun_prop) univ_mem continuous_coe.continuousOn coe_injective.injOn
    · rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
      have h := hsep a b hab
      rw [show z a - z b = r b * v - r a * u by linear_combination -(coe_injective e)] at h
      have h1 := (norm_sub_le _ _).trans_lt' h
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hr a).le, Real.norm_of_nonneg (hr b).le] at h1
      nlinarith [hr a, hr b, mem_closedBall_zero_iff.1 hu, mem_closedBall_zero_iff.1 hv]
  obtain ⟨E₁, hE₁⟩ := family y (fun _ => ρ) (fun _ => hρ) fun a b hab =>
    (disjoint_closedBall_closedBall_iff hρ.le hρ.le).1 (hy hab) |>.trans_eq (dist_eq_norm _ _)
  obtain ⟨E₂, hE₂⟩ := family z₀ r₀ hr₀ hsep₀
  obtain ⟨ψ, -, hψ⟩ := StringNet.DiscFamily.exists_isPush_eqOn
    RiemannSphere.isClosedTopologicalManifold_onePoint E₁ E₂ fun a => by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _
  have hψd : ∀ a, ∀ w ∈ closedBall (0 : ℂ) 1,
      ψ ((y a + ρ * w : ℂ) : OnePoint ℂ) = ((z₀ a + r₀ a * w : ℂ) : OnePoint ℂ) := fun a w hw => by
    have e1 := hE₁ a hw
    have e2 := hE₂ a hw
    simp only at e1 e2
    rw [← e1, ← e2]
    exact hψ a hw
  have hψP : ψ '' P = outerPart g := by
    rw [image_compl_eq ψ.bijective, outerPart, image_iUnion]
    congr 2
    funext j
    rw [← coe_image_ball _ hρ, image_image,
      ← coe_image_ball _ (by norm_num : (0 : ℝ) < 2 / 5)]
    refine image_congr fun w hw => ?_
    rw [hψd _ w (ball_subset_closedBall hw)]
    simp only [z₀, r₀, Fin.append_right]
  -- the placing of the torus
  let β : Fin g → Circle ≃ₜ Circle := fun j => ι.trans (α j)
  let K : Fin g → ℂ ≃ₜ ℂ := fun j =>
    radialHomeomorph (β j : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1)
  have hKn : ∀ j (z : ℂ), ‖K j z‖ = ‖z‖ := fun j z => norm_radialHomeomorph _ z
  have hKc : ∀ (j : Fin g) (z : Circle), K j z = β j z := fun j z => radialHomeomorph_coe _ z
  have hm : ∀ j, MapsTo (K j) (closedBall (0 : ℂ) 2) (closedBall 0 2) := fun j z hz => by
    rw [mem_closedBall_zero_iff, hKn]
    exact mem_closedBall_zero_iff.1 hz
  choose h hh using fun j => exists_homeomorph_torus_eqOn hdc hdi
    (hd₀c.comp (K j).continuous.continuousOn (hm j)) (hd₀i.comp (K j).injective.injOn (hm j))
  have hK : ∀ j (s : Set ℂ), (∀ u : ℂ, K j u ∈ s ↔ u ∈ s) → s ⊆ closedBall 0 1 →
      h j '' (d '' s) = d₀ '' s := fun j s hs hs1 => by
    have hKs : K j '' s = s := by
      ext u
      obtain ⟨v, rfl⟩ := (K j).surjective u
      rw [(K j).injective.mem_set_image, hs]
    rw [← image_comp, image_congr (f := h j ∘ d) (g := d₀ ∘ K j) fun u hu => hh j (hs1 hu),
      image_comp, hKs]
  have hhT : ∀ j, h j '' T = (d₀ '' ball 0 1)ᶜ := fun j => by
    rw [image_compl_eq (h j).bijective,
      hK j _ (fun u => by simp [hKn]) ball_subset_closedBall]
  have hhS : ∀ j, h j '' (d '' sphere 0 1) = d₀ '' sphere 0 1 := fun j =>
    hK j _ (fun u => by simp [hKn]) sphere_subset_closedBall
  have hψm : MapsTo ψ P (outerPart g) := mapsTo_iff_image_subset.2 hψP.subset
  have hhm : ∀ j, MapsTo (h j) T (d₀ '' ball 0 1)ᶜ := fun j =>
    mapsTo_iff_image_subset.2 (hhT j).subset
  refine ⟨fun p => H (e₁ (ψ p)), fun j t => H (f₀ j (h j t)), ?_, ?_, fun j => ⟨?_, ?_⟩,
    fun j z => ?_, fun i x hx => ?_, ?_, fun j p hp t ht he => ?_, fun i j hij => ?_⟩
  · exact H.continuous.comp_continuousOn (he₁c.comp ψ.continuous.continuousOn hψm)
  · exact H.injective.comp_injOn (he₁i.comp ψ.injective.injOn hψm)
  · exact H.continuous.comp_continuousOn ((hf₀ j).1.comp (h j).continuous.continuousOn (hhm j))
  · exact H.injective.comp_injOn ((hf₀ j).2.comp (h j).injective.injOn (hhm j))
  · have hz : (z : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (Circle.norm_coe z).le
    show H (f₀ j (h j (d z))) = H (e₀ (κ (ψ _)))
    rw [show h j (d z) = d₀ (K j z) from hh j hz, hKc, hψd _ _ hz]
    simp only [z₀, r₀, Fin.append_right, hκι]
    rw [← hα j (ι z)]
    rfl
  · show H (e₁ (ψ _)) = c i x
    rw [hψd _ _ hx]
    simp only [z₀, r₀, Fin.append_left]
    exact hH i hx
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨x, rfl⟩ := H.surjective x
    rcases hcov.symm.subset (mem_univ x) with ⟨p, hp, rfl⟩ | hx
    · left
      obtain ⟨q, hq, hqp⟩ := hψP.symm.subset ((hκP (κ.symm p)).1 (by simpa using hp))
      exact ⟨q, hq, by simp [e₁, hqp]⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨u, hu, rfl⟩ := (hhT j).symm.subset ht
      exact Or.inr (mem_iUnion.2 ⟨j, u, hu, rfl⟩)
  · have := hmeet j _ ((hκP _).2 (hψm hp)) _ (hhm j ht) (H.injective he)
    rw [← hhS j, (h j).injective.mem_set_image] at this
    exact this
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, e⟩
    exact disjoint_left.1 (hdisj hij) (mem_image_of_mem _ (hhm i ht))
      ⟨_, hhm j hu, H.injective e⟩

end Canon
