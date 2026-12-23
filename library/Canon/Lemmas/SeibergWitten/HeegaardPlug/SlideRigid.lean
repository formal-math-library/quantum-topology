/-
The surface of lines that slide is rigid.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticLocal
import Canon.Lemmas.SeibergWitten.VortexEnd.RigidSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAtEnds
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatCurvature
import Canon.Lemmas.SeibergWitten.VortexPosition.ShortTube

/-!
# The surface of lines that slide is rigid

The lines of a generator run from zero to zero, and a slide moves them inside of one handle, away
from the zeros and from the short orbit. So the surface of the moving lines has the geometric
properties for which solutions near it do not depend on clocks: it is connected, and it has no
sheets near the short orbit.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.isRigidSurface`
-/

open Complex Filter HeegaardFloer Metric Set
open SeibergWitten.VortexEnd SeibergWitten.VortexPosition SymmetricProductSpace Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {j : Fin g ⊕ Fin g} {E : Slide} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o}

namespace AlignedField.IsSlide

/-- The isotopy moves points in the part of the handle only. -/
theorem apply_eq_or (hK : N.IsSlide j E Θ K) (s s' : ℝ) (y : M) :
    y ∉ N.handle j '' E.part H ∧ Θ s ((Θ s').symm y) = y ∨
      y ∈ N.handle j '' E.part H ∧ Θ s ((Θ s').symm y) ∈ N.handle j '' E.part H := by
  have h1 {z : M} (hz : z ∉ N.handle j '' E.part H) := (hK.eq_of_notMem z hz).1
  by_cases hy : y ∈ N.handle j '' E.part H
  · refine .inr ⟨hy, by_contra fun h2 => ?_⟩
    rw [(Θ s).injective (h1 h2 s)] at h2
    have h3 := h1 h2 s'
    rw [Diffeomorph.apply_symm_apply] at h3
    exact h2 (h3 ▸ hy)
  · have h2 : (Θ s').symm y = y :=
      (Θ s').injective (((Θ s').apply_symm_apply y).trans (h1 hy s').symm)
    exact .inl ⟨hy, by rw [h2, h1 hy]⟩

/-- The axes of the handles are at rest. -/
theorem axis_notMem (hK : N.IsSlide j E Θ K) (hd : 0 ≤ d) (hB : H.radius d + 1 ≤ B)
    (i : Fin g ⊕ Fin g) {r : ℝ} (hr : r ∈ Icc 0 (H.radius 0)) :
    N.handle i (spacePoint (r, 0)) ∉ N.handle j '' E.part H := by
  rintro ⟨p, hp, h⟩
  have h1 : p ∈ (N.handle j).source := (N.isScaled j).source_eq ▸ hK.isFlat.part_subset hB hp
  have h2 : spacePoint (r, 0) ∈ (N.handle i).source := N.axis_mem_source i (by
    rw [abs_of_nonneg hr.1]
    linarith [hr.2, H.strictMono_radius.monotone hd])
  obtain rfl | hij := eq_or_ne i j
  · obtain rfl := (N.handle i).injOn h1 h2 h
    have h3 : √((spacePoint (r, 0)) 0 ^ 2 + (spacePoint (r, 0)) 1 ^ 2) = r := by
      simp [spacePoint, Real.sqrt_sq hr.1]
    have h4 := H.strictMono_radius (show 0 < E.first by linarith [hK.isFlat.one_le])
    linarith [hr.2, h3 ▸ hp.1.1]
  · exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source h2))
      (.inl (h ▸ (N.handle j).map_source h1))

/-- The parts of the rays on which the field has the direction of the ray belong to the lines, and
they are at rest. -/
theorem mem_stillLines (hK : N.IsSlide j E Θ K) (hμ : 0 < μ) (hd : 0 ≤ d) (hB : H.radius d + 1 ≤ B)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {St : StillSet he u (Fin g ⊕ Fin g)} {i : Fin g ⊕ Fin g}
    {l : ℝ} (hl : l ≤ H.radius 0)
    (hc : IsRayChart (St.chart i) (N.handle i) H.speed (zeroSign i) μ l (1 / 8))
    (x : SymmetricProductSpace S g) (x' : Fin g ⊕ Fin g → ℝ) {t : ℝ}
    (ht : (t, (0 : ℂ)) ∈ (St.chart i).region) (ht0 : 0 ≤ (St.chart i).length t) (s s' : ℝ) :
    let y := (St.chart i).toFun (t, 0)
    y ∈ N.stillLines x x' ∧ Θ s ((Θ s').symm y) = y := by
  obtain ⟨r, hr, -, h6⟩ := hc.exists_spacePoint_eq H.isRayProfile hμ ht ht0
  have h7 : r ∈ Icc 0 (H.radius 0) := ⟨hr.1, hr.2.le.trans hl⟩
  exact ⟨.inr ⟨i, r, h7, h6⟩, (hK.apply_eq_or s s' _).elim And.right fun h8 =>
    (hK.axis_notMem hd hB i h7 (h6 ▸ h8.1)).elim⟩

/-- **The surface of lines that slide is rigid.** -/
theorem isRigidSurface [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space S]
    [CompactSpace S] (hK : N.IsSlide j E Θ K) (hD : IsPlugDiagram a b c T) (hμ : 0 < μ) (hd : 0 ≤ d)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hshort : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {x' : Fin g ⊕ Fin g → ℝ} {K₁ κ ℓ η : ℝ} (hℓ : 0 < ℓ) {G : ExactField o}
    {V₁ : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K₁ κ ℓ η (fun _ => x) (fun _ => G)
      (fun j => (N.guide j fun _ => x' j).curve) V₁) {u : (y : M) → TangentSpace (𝓡 3) y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (K 0).isFrame u))
    (hn1 : ∀ y, direction (K 0).isFrame u y ⬝ᵥ direction (K 0).isFrame u y = 1)
    {St : StillSet (K 0).isFrame u (Fin g ⊕ Fin g)} {l : ℝ} (hl : l ∈ Ioc 0 (H.radius 0))
    (hc : ∀ j, IsRayChart (St.chart j) (N.handle j) H.speed (zeroSign j) μ l (1 / 8)) {W : Set M}
    (hSW : St.carrier ⊆ W) (hWE : Disjoint W (N.handle j '' E.part H))
    (hWs : ∀ y ∈ N.stillLines x x', y ∈ W → ∃ j, ∃ r ∈ Ico 0 l, N.handle j (spacePoint (r, 0)) = y)
    (h0 : ∀ y ∈ St.domain, St.field y = 0 → ∃ j, N.handle j 0 = y)
    (hFK : ∀ y ∈ F.short.image F.short.radius, ∀ k, (K 0).frame k y = F.frame k y) {ρ : ℝ}
    (hρ : 0 < ρ) (hρF : ρ ≤ F.short.radius) {k : ℕ} {χ : Fin g ⊕ Fin g → M → ℝ} {V : Set M}
    {v : ℝ → M → Fin 3 → ℝ} {h : ℝ → M → ℝ} {σ : ℝ → M → ℍ[ℝ]} {c' : ℝ → ℝ} (hc' : Continuous c')
    {s₁ : ℝ} :
    let T' (_ : Unit) : VortexLine.LinearTube (K 0).frame := (F.short.congr hFK).shrink hρ hρF
    let X : Set (ℝ × M) := {p | p.2 ∈ (fun y => Θ (c' p.1) ((Θ s₁).symm y)) '' N.stillLines x x'}
    St.HasSurface v h T' (fun _ => k) (fun _ => k) (fun _ => k) (fun _ => F.short.rotation 0) V X
      (fun _ _ _ => 0) (fun _ _ _ => 0) σ →
    St.IsInvertible χ v T' (fun _ => k) (fun _ => k) (fun _ => k) σ ![] ![] →
    (∀ (ς : ℤˣ) (v' : M → Fin 3 → ℝ) (σ' : M → ℍ[ℝ]),
      (∀ y, Tendsto (fun t => v ((ς : ℤ) * t) y) atTop (𝓝 (v' y)) ∧
        Tendsto (fun t => σ ((ς : ℤ) * t) y) atTop (𝓝 (σ' y))) →
      St.IsInvertible χ (fun _ => v') T' (fun _ => k) (fun _ => k) (fun _ => k) (fun _ => σ') ![]
        ![]) →
    St.IsRigidSurface χ v T' (fun _ => k) (fun _ => k) (fun _ => k) (fun _ => F.short.rotation 0) V
      X σ ![] ![] := by
  intro T' X hS hinv hend
  set Q := N.handle j '' E.part H
  have hBd : H.radius d + 1 ≤ B := by linarith [H.strictMono_radius (lt_add_one d)]
  have hB1 : H.radius 1 < B := by
    linarith [H.strictMono_radius.monotone (show 1 ≤ d + 1 by linarith)]
  have hB0 : H.radius 0 < B := (H.strictMono_radius one_pos).trans hB1
  have hpart : E.part H ⊆ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ hK.isFlat.part_subset hBd
  have hQt : Q ⊆ (N.handle j).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (N.handle j).map_source (hpart hp)
  obtain ⟨-, hxc⟩ := hD.nodup_points hx
  have hxc' (p : S) (hp : p ∈ points x) : p ∉ c.symm '' closedBall 0 1 := fun h =>
    hxc p hp (image_mono (closedBall_subset_closedBall one_le_two) h)
  have hprod : N.surface (fun _ => x) (fun j => (N.guide j fun _ => x' j).curve) =
      univ ×ˢ N.stillLines x x' := AlignedField.surface_eq_prod fun j s t _ => by
    simp [guide, edgeGuide, edgeCurve]
  have hmem {t : ℝ} {y : M} (hy : y ∈ N.stillLines x x') :
      (t, y) ∈ N.surface (fun _ => x) fun j => (N.guide j fun _ => x' j).curve :=
    hprod ▸ ⟨trivial, hy⟩
  -- the lines do not meet the tube
  have hline (y : M) (hy : y ∈ N.stillLines x x') : y ∉ F.short.image F.short.radius := by
    intro hy'
    obtain ⟨ζ, hζ, p, hp, hp0, h1⟩ := (hG.mem_surface_iff_of_mem_short hD.lt hD.irrational hμ hd hB0
      (x := (0, y)) hy').1 (hmem hy)
    have h2 : (p, 2 - ζ.re) ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo hp0
      ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩
    have h3 := hshort y hy'
    rw [← show F.page (p, 2 - ζ.re) = y from congrArg Prod.snd h1, F.winding_page _ h2,
      norm_exp_time, F.height_eq_zero _ (hxc' p hp)] at h3
    norm_num at h3
  have hX (p : ℝ × M) (hp : p ∈ X) : p.2 ∉ F.short.image F.short.radius := by
    obtain ⟨y, hy, hyp⟩ := hp
    rw [← hyp]
    obtain ⟨-, h1⟩ | ⟨-, h1⟩ := hK.apply_eq_or (c' p.1) s₁ y
    · beta_reduce
      rw [h1]
      exact hline y hy
    · exact fun h2 => (hshort _ h2).not_gt (hH j _ (hQt h1))
  -- the part of the handle
  have hQc : IsCompact Q := by
    refine IsCompact.image_of_continuousOn ((isCompact_closedBall 0 B).of_isClosed_subset ?_
      ((hK.isFlat.part_subset hBd).trans ball_subset_closedBall)) ((N.handle j).continuousOn.mono
        hpart)
    exact (isClosed_Icc.preimage (f := fun p : EuclideanSpace ℝ (Fin 3) => √(p 0 ^ 2 + p 1 ^ 2))
      (by fun_prop)).inter (isClosed_le (f := fun p : EuclideanSpace ℝ (Fin 3) => |p 2|)
        (by fun_prop) continuous_const)
  have hQT : Q ⊆ St.offZeros T' := by
    refine fun y hy => ⟨fun h1 h2 => ?_, fun _ t ht => ?_⟩
    · obtain ⟨i, rfl⟩ := h0 y h1 h2
      refine hK.axis_notMem hd hBd i (left_mem_Icc.2 (H.radius_pos le_rfl).le) (?_ : _ ∈ Q)
      convert hy
      ext k
      fin_cases k <;> simp [spacePoint]
    · have h1 := hH j _ (hQt hy)
      rw [(F.winding_eq_zero_iff y).2 ⟨t, ht.symm⟩, norm_zero] at h1
      norm_num at h1
  refine
    { isInvertible := hinv
      exists_end := fun ς => ?_
      exists_isAxisChart := fun i => i.elim0
      exists_length_eq := fun j => (hc j).isCubic (zeroSign_eq j) hμ hl.1 (by norm_num)
        H.isRayProfile.eventually_eq
      exists_isPreconnected := fun ε' _ => ⟨0, fun s x₁ _ hx₁ A' hA' hAT => ?_⟩
      ne_core := fun p hp _ t h1 => hX p hp ⟨(t, 0), by simpa using F.short.radius_pos, h1⟩
      exists_isStableTube := fun _ => ?_ }
  · obtain ⟨v', μ', σ', L', h1, h2, h3⟩ := hS.exists_end hn hn1 ς
    exact ⟨v', μ', σ', _, L', h1, h2, h3, by simpa only [ite_self] using hend ς v' σ' h1⟩
  · obtain ⟨A₁, h1, h2, h3⟩ := hG.exists_isPreconnected_still (St := St) (V := V)
      (by linarith [hD.lt]) hℓ hμ hε hd hB1 hF continuousOn_const (by
        simp only [show c.symm 0 ∉ points x from fun h1 => hxc' _ h1 ⟨0, by simp, rfl⟩]
        simp) ⟨0, fun ζ _ _ => hxc'⟩ (by norm_num) hc hl.2 (fun p hp hpV => hWs _ (hprod ▸ hp).2
          (hSW (interior_subset (hS.subset_interior hpV)))) h0 hFK hρ hρF hx₁ (A' ∪ Q)
            (hA'.union hQc) (union_subset hAT hQT)
    refine ⟨A₁ ∪ Q, union_subset h1 hQT, h2.union hQc, fun p hp hpA => ?_⟩
    have hray (i) {t} h4 h5 s := hK.mem_stillLines hμ hd hBd hl.2 (hc i) x x' (t := t) h4 h5 s s₁
    obtain ⟨y, hy, hyp⟩ : ∃ y ∈ N.stillLines x x', Θ (c' p.1) ((Θ s₁).symm y) = p.2 := by
      obtain ⟨hp, -⟩ | ⟨i, t, h4, h5, h6⟩ := hp
      · exact hp
      · obtain ⟨h7, h8⟩ := hray i h4 h5.le (c' p.1)
        exact ⟨_, h7, h8.trans h6⟩
    have hyA : y ∈ A' ∪ Q := (hK.apply_eq_or (c' p.1) s₁ y).imp
      (fun h4 => by rwa [← h4.2, hyp]) And.left
    obtain ⟨C, hC, hC', hyC, i, t, hit⟩ := h3 (p.1, y) (hmem hy) hyA
    refine ⟨(fun q : ℝ × M => (q.1, Θ (c' q.1) ((Θ s₁).symm q.2))) '' C, ?_, hC'.image _ ?_,
      ⟨_, hyC, Prod.ext rfl hyp⟩, .inl ⟨i, t, _, hit, Prod.ext rfl ?_⟩⟩
    · rintro _ ⟨⟨τ, z⟩, hz, rfl⟩
      obtain ⟨h4, -, h5⟩ := hC hz
      have h6 := hK.apply_eq_or (c' τ) s₁ z
      refine ⟨?_, trivial, h6.elim (fun h7 => .inl (mem_of_eq_of_mem h7.2 h5)) fun h7 => .inr h7.2⟩
      obtain ⟨h7, h8⟩ | ⟨i, t, h7, h8, h9⟩ := h4
      · exact .inl ⟨⟨z, (hprod ▸ h7).2, rfl⟩, fun h9 => h6.elim (fun h10 => h8 (h10.2 ▸ h9))
          fun h10 => disjoint_left.1 hWE (hSW (interior_subset (hS.subset_interior h9))) h10.2⟩
      · obtain rfl : (St.chart i).toFun (t, 0) = z := h9
        exact .inr ⟨i, t, h7, h8, (hray i h7 h8.le (c' τ)).2.symm⟩
    · have h4 := hK.isIsotopy.1.continuous.comp ((hc'.comp continuous_fst).prodMk
        ((Θ s₁).symm.continuous.comp continuous_snd))
      exact (continuous_fst.prodMk h4).continuousOn
    · obtain ⟨h4, h5⟩ := hx₁ i 1 ⟨one_pos, le_rfl⟩
      rw [one_mul] at h4 h5
      exact (hray i h4 h5.le (c' _)).2
  · obtain ⟨m, hm⟩ := F.short_rotation
    have h1 : IsStableTube 1 (F.short.rotation 0) 0 0 (Fin.elim0 : Fin 0 → ℂ → ℂ)
        (Fin.elim0 : Fin 0 → ℂ → ℂ) := isStableTube_of_le (c := 1) (by linarith [hD.lt])
      hD.irrational (hm 0) (by norm_num; linarith [hD.lt]) ⟨fun i => i.elim0, ⟨1, fun i => i.elim0⟩,
        fun i => i.elim0, ⟨1, one_pos, fun i => i.elim0⟩⟩ one_pos (fun i => i.elim0) _
    have h2 (q : ℂ × ℂ) (hq : ‖q.2‖ < ρ / 2) : (T' ()).flatBox (F.short.rotation 0) q ∉ X := by
      refine fun h2 => hX _ h2 ⟨_, ?_, rfl⟩
      change ‖exp (F.short.rotation 0 * q.1.im * I) * q.2‖ < F.short.radius
      rw [VortexLine.LinearTube.norm_exp_mul_snd _ q]
      linarith
    have h3 : (T' ()).period = 1 := F.short_period
    refine ⟨0, ρ / 2, 0, 0, Fin.elim0, Fin.elim0, ⟨rfl, rfl⟩,
      fun t => ⟨(hm t).trans (hm 0).symm, F.short_shear t⟩, ?_, ⟨half_pos hρ, half_lt_self hρ⟩,
      fun _ _ => ⟨fun i => i.elim0, fun i => i.elim0⟩, fun q y _ hy =>
        ⟨iff_of_false (h2 (q, y) hy) fun ⟨i, _⟩ => i.elim0,
          iff_of_false (h2 (-q, y) hy) fun ⟨i, _⟩ => i.elim0⟩⟩
    rw [h3, mul_one]
    exact { h1 with
      exists_rates := fun _ => ⟨0, 0, ⟨1, one_pos, by simp⟩, fun j s _ _ _ => by
        rw [neg_zero]
        exact le_total s 0⟩ }

end AlignedField.IsSlide

end SeibergWitten.HeegaardPlug
