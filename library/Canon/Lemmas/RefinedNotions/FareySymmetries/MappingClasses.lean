/-
The symmetries of the Farey set of a surface up to deck transformations are its mapping classes.
-/
import Canon.Lemmas.QuantumTeichmuller.SymmetryRealization
import Canon.Lemmas.Surface.FatGraph.LiftOrientation
import Canon.Lemmas.FareySet.LiftEquivariance
import Canon.Lemmas.FareySet.SymmetryIsotopy
import Canon.Lemmas.Teichmuller.Penner.Isotopy
import Canon.Lemmas.Topology.SphereReflectionIsotopy
import Canon.Surface.Homeotopy

/-!
# Symmetries of the Farey set and mapping classes

Let `S` be a surface with an ideal triangulation.  The bijections of its Farey set that preserve the
cyclic order and normalise the action of the fundamental group are those induced by the lifts of the
homeomorphisms of `S` that preserve orientation.  Up to deck transformations they are the mapping
classes of `S`.  This is the theorem of Dehn, Nielsen and Baer on the Farey set.

## Main results

* `RefinedNotions.FareySymmetries.exists_homeomorph`: every symmetry is induced by a
  homeomorphism.
* `RefinedNotions.FareySymmetries.mem_orderNormalizer_iff`: a permutation of the cusps induced by a
  homeomorphism is a symmetry exactly when the homeomorphism preserves orientation.
* `RefinedNotions.FareySymmetries.exists_mulEquiv_homeoMod`: the mapping class group.
-/

open Filter Topology FareySet Manifold
open scoped Manifold

namespace RefinedNotions.FareySymmetries

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {ι : Type*}

/-- **Every symmetry of the Farey set is induced by a homeomorphism.** -/
theorem exists_homeomorph (T : IdealTriangulation G p cusp ι) (Φ : orderNormalizer G C) :
    ∃ φ : S ≃ₜ S, IsSymmetryOver p cusp φ Φ := by
  obtain ⟨φ, ψ, hφ, -, hc⟩ := T.exists_homeomorph_of_orderNormalizer Φ
  obtain ⟨Φ', hΦ'⟩ := T.exists_perm_cusp hφ
  refine ⟨φ, ψ, hφ, fun c => ?_⟩
  rw [hΦ']
  congr 1
  by_contra h
  have h1 := hc c
  rw [hΦ'] at h1
  exact h1.ne (disjoint_iff.1 (T.disjoint_cusp _ _ h))

/-- A deck transformation is a lift of the identity. -/
theorem isSymmetryOver_toPerm (T : IdealTriangulation G p cusp ι) (g : G) :
    IsSymmetryOver p cusp (1 : S ≃ₜ S) (MulAction.toPerm g) :=
  have := T.isQuotientCoveringMap.toContinuousConstSMul
  ⟨Homeomorph.smul g, fun _ => T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩,
    fun c => T.map_smul_cusp g c⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]

/-- A lift of a homeomorphism is a symmetry of the Farey set exactly when the homeomorphism
preserves orientation. -/
theorem mem_orderNormalizer_iff (T : IdealTriangulation G p cusp ι)
    (o : Manifold.Orientation (𝓡 2) S) {φ : S ≃ₜ S} {Φ : Equiv.Perm C}
    (h : IsSymmetryOver p cusp φ Φ) : Φ ∈ orderNormalizer G C ↔ o.HomeomorphPreserves o φ := by
  obtain ⟨ψ, hψ, hc⟩ := h
  refine ⟨fun hΦ => ?_, fun hφ => ?_⟩
  · have hp := T.isQuotientCoveringMap
    have := hp.surjective.connectedSpace hp.continuous
    obtain ⟨d, θ, hd, hi, hlt, hlim, hθ⟩ := T.exists_disc
    obtain ⟨c, -⟩ := T.exists_three
    obtain ⟨v, x, y, hvxy, -⟩ := IdealTriangulation.exists_isCorner_of_cusp T.not_crosses
      T.finite_crosses T.exists_crosses T.exists_three c
    obtain ⟨g, U, hU, hg, hgi, w, hw, key⟩ : ∃ (g : ℂ → E) (U : Set ℂ), IsOpen U ∧
        ContinuousOn g U ∧ Set.InjOn g U ∧ ∃ w ∈ U, ∀ (h : E → ℂ) (η : C → Real.Angle),
        Continuous h → Function.Injective h → (∀ e, ‖h e‖ < 1) →
        (∀ c, Tendsto h (cusp c) (𝓝 ((η c).toCircle : ℂ))) → sbtw (η v) (η x) (η y) →
        Complex.localSign (fun z => h (g z)) w = 1 := by
      obtain ⟨n, T₀, q, -, -, -, -, hL⟩ := T.exists_surface
      obtain ⟨L, hLc, hLp, hv, hx, hy⟩ := hL v x y hvxy
      generalize q (v, x, y) = fk at hLp hv hx hy
      obtain ⟨f, k⟩ := fk
      obtain ⟨-, hAi⟩ := T₀.continuousOn_injOn_lift f hi (hd.comp hLc) hLp
      obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w : ℂ, 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1 :=
        ⟨⟨1 / 4, 1 / 4⟩, by norm_num, by norm_num, by norm_num⟩
      refine ⟨fun z => L (Surface.complexTriangle z),
        {z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1},
        (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const)),
        hLc.comp_continuousOn (Surface.continuousOn_complexTriangle.mono
          fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩),
        fun a ha b hb e => hAi ha hb (congrArg d e), w, ⟨hw1, hw2, hw3⟩,
        fun h η hc' hi' hlt' hlim' hs => ?_⟩
      obtain ⟨u, hu⟩ : ∃ u : Fin 3 → C,
        u = (![![v, x, y], ![y, v, x], ![x, y, v]] : Fin 3 → Fin 3 → C) k := ⟨_, rfl⟩
      have hs' : sbtw (η (u 0)) (η (u 1)) (η (u 2)) := by
        have h2 := sbtw_cyclic_left hs
        have h1 := sbtw_cyclic_left h2
        subst hu
        fin_cases k
        exacts [hs, h1, h2]
      have h01 : η (u 0) ≠ η (u 1) := fun e => by
        rw [e] at hs'
        exact sbtw_irrefl_left hs'
      have h12 : η (u 1) ≠ η (u 2) := fun e => by
        rw [e] at hs'
        exact sbtw_irrefl_right hs'
      have h02 : η (u 0) ≠ η (u 2) := fun e => by
        rw [e] at hs'
        exact sbtw_irrefl_left_right hs'
      have hne : Function.Injective fun j => η (u j) := fun i j e => by
        fin_cases i <;> fin_cases j <;>
          first
          | rfl
          | exact (h01 e).elim
          | exact (h01 e.symm).elim
          | exact (h12 e).elim
          | exact (h12 e.symm).elim
          | exact (h02 e).elim
          | exact (h02 e.symm).elim
      exact (T₀.localSign_lift_eq_one_iff_sbtw f (p := p) hi' hlt' (hc'.comp hLc) hLp
        (θ := fun j => η (u j)) (hne.ne (by decide)) (hne.ne (by decide)) (hne.ne (by decide))
        (fun j => (hlim' (u j)).comp (f := L) (by
          subst hu
          fin_cases k <;> fin_cases j
          exacts [hv, hx, hy, hy, hv, hx, hx, hy, hv])) hw1 hw2 hw3).2 hs'
    let ω := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
    have h := localSign_lift_comp_eq_mul o hd hi hp.isCoveringMap.isLocalHomeomorph ω hψ hU hg hgi
      hw
    have ht : ∀ c, Tendsto ψ (cusp c) (cusp (Φ c)) := fun c => (hc c).le
    rw [show Complex.localSign (fun z => d (ψ (g z))) w = 1 from
        key (fun e => d (ψ e)) (fun c => θ (Φ c)) (hd.comp ψ.continuous) (hi.comp ψ.injective)
          (fun e => hlt (ψ e)) (fun c => (hlim (Φ c)).comp (ht c))
          ((hθ (Φ v) (Φ x) (Φ y)).1 ((orderNormalizer.sbtw_apply_iff ⟨Φ, hΦ⟩).2 hvxy.1)),
      show Complex.localSign (fun z => d (g z)) w = 1 from
        key d θ hd hi hlt hlim ((hθ v x y).1 hvxy.1), mul_one] at h
    refine Manifold.Orientation.homeomorphPreserves_of_localSign_eq ω fun z => ?_
    have hz := o.localSign_planarChart_mul_sign_eq o φ ω z (p (g w))
    rw [← h] at hz
    rcases sign_unit_mul (o.sign_eq_one_or ω z) (o.sign_eq_one_or ω (φ z)) with e | e <;>
      rw [e] at hz ⊢ <;> linarith
  · obtain ⟨α, -, hα⟩ := T.exists_mulEquiv_of_lift hψ hc
    refine ⟨fun a b c => ?_, fun g => ⟨α g, hα g⟩,
      fun g => ⟨α.symm g, fun c => by rw [hα, α.apply_symm_apply]⟩⟩
    rw [btw_iff_not_sbtw, btw_iff_not_sbtw, T.sbtw_map_iff_of_homeomorphPreserves hφ hψ hc]

omit [IsManifold (𝓡 2) 1 S] in
/-- Every homeomorphism has a lift to the universal cover, which permutes the cusps. -/
theorem exists_perm (T : IdealTriangulation G p cusp ι) (φ : S ≃ₜ S) :
    ∃ Φ : Equiv.Perm C, IsSymmetryOver p cusp φ Φ := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have := T.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨ψ, -, hψ, -⟩ := T.isQuotientCoveringMap.exists_lift_homeomorph φ
  obtain ⟨Φ, hΦ⟩ := T.exists_perm_cusp hψ
  exact ⟨Φ, ψ, hψ, hΦ⟩

variable [T2Space S]

omit [IsManifold (𝓡 2) 1 S] in
/-- The last stage of an isotopy from the identity has a lift that keeps all cusps. -/
theorem isSymmetryOver_one_of_isotopy (T : IdealTriangulation G p cusp ι)
    (F : C(unitInterval × S, S)) (hF : ∀ t, IsHomeomorph fun x => F (t, x))
    (hF0 : ∀ x, F (0, x) = x) {φ : S ≃ₜ S} (hF1 : ∀ x, F (1, x) = φ x) :
    IsSymmetryOver p cusp φ 1 := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨Φ, hΦ⟩ := exists_perm T φ
  obtain ⟨g, hg⟩ := T.exists_smul_of_isotopy F hF hF0 hF1 .one hΦ
  have h := (isSymmetryOver_toPerm T g⁻¹).mul hΦ
  rwa [one_mul, show MulAction.toPerm g⁻¹ * Φ = 1 from Equiv.ext fun c => by
    simp [hg]] at h

/-- **A homeomorphism is isotopic to the identity exactly when it has a lift that keeps all
cusps.** -/
theorem isotopicThrough_one_iff (T : IdealTriangulation G p cusp ι)
    (o : Manifold.Orientation (𝓡 2) S) {φ : S ≃ₜ S} :
    Homeomorph.IsotopicThrough (Surface.homeoGroup o ∅) φ 1 ↔ IsSymmetryOver p cusp φ 1 := by
  refine ⟨fun h => ?_, fun ⟨ψ, hψ, hc⟩ => ?_⟩
  · obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h.symm
    refine isSymmetryOver_one_of_isotopy T F (fun t => ?_) h0 h1
    obtain ⟨k, -, hk⟩ := hF t
    exact (funext hk : ⇑k = _) ▸ k.isHomeomorph
  · obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (Sphere.isotopicThrough_top_iff.2
      (T.isotopicB_refl_of_lift φ ψ (fun e => (hψ e).symm) fun c => (hc c).le))
    refine (Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t => ?_⟩).symm
    obtain ⟨k, -, hk⟩ := hF t
    refine ⟨k, ⟨(mem_orderNormalizer_iff T o (isSymmetryOver_one_of_isotopy T
      (F.comp ⟨fun q => (t * q.1, q.2), by fun_prop⟩) (fun s => ?_) (fun x => ?_)
      fun x => ?_)).1 (one_mem _), ?_, ?_⟩, hk⟩
    · obtain ⟨l, -, hl⟩ := hF (t * s)
      exact (funext hl : ⇑l = _) ▸ l.isHomeomorph
    · simpa using h0 x
    · simpa using (hk x).symm
    · simp [ModelWithCorners.Boundaryless.boundary_eq_empty, Homeomorph.fixing]
    · simp [Homeomorph.preserving]

omit [IsManifold (𝓡 2) 1 S] in
/-- The symmetries induced by the lifts of one homeomorphism are one class modulo the deck
transformations. -/
theorem mk_eq_mk_iff (T : IdealTriangulation G p cusp ι) {φ : S ≃ₜ S} {Φ Φ' : orderNormalizer G C}
    (h : IsSymmetryOver p cusp φ Φ) :
    (Φ : MappingClassGroup G C) = Φ' ↔ IsSymmetryOver p cusp φ Φ' := by
  rw [eq_comm, QuotientGroup.eq_iff_div_mem, mem_deckSymmetries]
  constructor
  · rintro ⟨g, hg⟩
    have h1 := (isSymmetryOver_toPerm T g).mul h
    rwa [one_mul, show MulAction.toPerm g * (Φ : Equiv.Perm C) = (Φ' : Equiv.Perm C) from
      Equiv.ext fun c => by simpa [div_eq_mul_inv] using (hg ((Φ : Equiv.Perm C) c)).symm] at h1
  · intro h'
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    obtain ⟨g, hg⟩ := T.exists_smul_of_isotopy .snd (fun _ => (Homeomorph.refl S).isHomeomorph)
      (fun _ => rfl) (fun _ => rfl) h h'
    exact ⟨g, fun c => by simp [div_eq_mul_inv, hg]⟩

/-- **The theorem of Dehn, Nielsen and Baer on the Farey set**: the mapping class group of a surface
is the group of the symmetries of its Farey set, up to deck transformations.  A mapping class
corresponds to the permutations of the cusps that its lifts induce. -/
theorem exists_mulEquiv_homeoMod (T : IdealTriangulation G p cusp ι)
    (o : Manifold.Orientation (𝓡 2) S) :
    ∃ e : Surface.HomeoMod o ∅ ≃* MappingClassGroup G C,
      ∀ (φ : Surface.homeoGroup o ∅) (Φ : orderNormalizer G C),
        e (Surface.HomeoMod.mk φ) = QuotientGroup.mk Φ ↔
          IsSymmetryOver p cusp (φ : S ≃ₜ S) Φ := by
  have hex : ∀ φ : Surface.homeoGroup o ∅, ∃ Φ : orderNormalizer G C,
      IsSymmetryOver p cusp (φ : S ≃ₜ S) Φ := fun φ => by
    obtain ⟨Φ, hΦ⟩ := exists_perm T (φ : S ≃ₜ S)
    exact ⟨⟨Φ, (mem_orderNormalizer_iff T o hΦ).2 φ.2.1⟩, hΦ⟩
  choose Φ hΦ using hex
  let F : Surface.homeoGroup o ∅ →* MappingClassGroup G C :=
    MonoidHom.mk' (fun φ => Φ φ) fun φ φ' =>
      (mk_eq_mk_iff T (hΦ (φ * φ'))).2 ((hΦ φ).mul (hΦ φ'))
  have hF : ∀ φ Ψ, F φ = QuotientGroup.mk Ψ ↔ IsSymmetryOver p cusp (φ : S ≃ₜ S) Ψ :=
    fun φ Ψ => mk_eq_mk_iff T (hΦ φ)
  have hker : Homeomorph.isotopicToOne (Surface.homeoGroup o ∅) = F.ker :=
    Subgroup.ext fun φ => (isotopicThrough_one_iff T o).trans (hF φ 1).symm
  have hsurj : Function.Surjective F := fun Ψ => by
    obtain ⟨Ψ, rfl⟩ := QuotientGroup.mk_surjective Ψ
    obtain ⟨φ, hφ⟩ := exists_homeomorph T Ψ
    exact ⟨⟨φ, (mem_orderNormalizer_iff T o hφ).1 Ψ.2,
      by simp [ModelWithCorners.Boundaryless.boundary_eq_empty, Homeomorph.fixing],
      by simp [Homeomorph.preserving]⟩, (hF _ _).2 hφ⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective F hsurj), hF⟩

end RefinedNotions.FareySymmetries
