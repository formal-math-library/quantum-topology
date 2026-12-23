/-
Pointed curves of genus one as tori.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.TorusFamily
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Lattice
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation
import Mathlib.Analysis.Complex.Liouville

/-!
# Pointed tori

A smooth curve of genus one with marked points is a torus `ℂ / (ℤ + τ ℤ)` with the marks at the
images of points `a j`; these determine its class.  A biholomorphism of two tori fixing the
origins is multiplication by a number carrying periods to periods.  Forgetting the last point and
relabelling act on the points.

## Main definitions

* `IsPointedTorus τ a C`.

## Main results

* `exists_mul_of_biholomorph`: the biholomorphisms of tori fixing the origins.
* `exists_isPointedTorus`, `exists_isPointedTorus_of_smooth`: tori and smooth curves.
* `IsPointedTorus.mk_eq`, `IsPointedTorus.exists_mul_of_mk_eq`: the classes.
* `IsPointedTorus.comp_affine`, `IsPointedTorus.automorphismCount_eq`: changes of coordinates and
  automorphisms.
* `IsPointedTorus.isStabilisation`, `IsPointedTorus.relabel`: forgetting and relabelling.
-/

open Function Set Topology Filter
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

universe u

variable {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- **A biholomorphism of tori fixing the origins is a multiplication.** -/
theorem exists_mul_of_biholomorph [CompactSpace X] {τ τ' : ℂ} {p : ℂ → X} {p' : ℂ → Y}
    (hp : IsTorusMap τ p) (hp' : IsTorusMap τ' p') (e : RiemannSurface.Biholomorph X Y)
    (h0 : e.toEquiv (p 0) = p' 0) : ∃ c : ℂ, c ≠ 0 ∧ ∀ z, e.toEquiv (p z) = p' (c * z) := by
  classical
  set G : ℂ → Y := fun z => e.toEquiv (p z) with hG
  have hGd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := e.mdifferentiable_toFun.comp hp.mdifferentiable
  -- a holomorphic lift near every point
  have hlift : ∀ z w, p' w = G z → ∃ F : ℂ → ℂ, F z = w ∧
      ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ F u ∧ p' (F u) = G u := fun z w hw => by
    obtain ⟨P, hwP, hP, hPd⟩ := hp'.exists_localInverse w
    have hmem : G z ∈ P.target := hw ▸ hP ▸ P.map_source hwP
    refine ⟨fun u => P.symm (G u), by
      show P.symm (G z) = w
      rw [← hw, ← hP]
      exact P.left_inv hwP, ?_⟩
    filter_upwards [(hGd z).continuousAt.preimage_mem_nhds (P.open_target.mem_nhds hmem)] with u hu
    refine ⟨mdifferentiableAt_iff_differentiableAt.1 (((hPd _ hu).mdifferentiableAt
      (P.open_target.mem_nhds hu)).comp u (hGd u)), ?_⟩
    rw [← hP]
    exact P.right_inv hu
  -- two lifts near a point differ by a constant there
  have hdiff : ∀ z {F F' : ℂ → ℂ}, ContinuousAt F z → ContinuousAt F' z →
      (∀ᶠ u in 𝓝 z, p' (F u) = p' (F' u)) → F' =ᶠ[𝓝 z] fun u => F u + (F' z - F z) := by
    intro z F F' hF hF' h
    obtain ⟨P, hzP, hP, -⟩ := hp'.exists_localInverse (F' z)
    have hF₂ : ContinuousAt (fun u => F u + (F' z - F z)) z := hF.add continuousAt_const
    filter_upwards [h, hF'.preimage_mem_nhds (P.open_source.mem_nhds hzP),
      hF₂.preimage_mem_nhds (P.open_source.mem_nhds (by simpa using hzP))] with u hu h₁ h₂
    refine P.injOn h₁ h₂ ?_
    rw [hP, hp'.apply_add (v := F u) h.self_of_nhds]
    exact hu.symm
  choose W hW using fun z => hp'.surjective (G z)
  choose F hFz hF using fun z => hlift z (W z) (hW z)
  set L : ℂ → ℂ := fun z => deriv (F z) z with hL
  have hLeq : ∀ z {F' : ℂ → ℂ}, (∀ᶠ u in 𝓝 z, DifferentiableAt ℂ F' u ∧ p' (F' u) = G u) →
      deriv F' z = L z := fun z F' h => by
    have := hdiff z (hF z).self_of_nhds.1.continuousAt h.self_of_nhds.1.continuousAt
      (by filter_upwards [hF z, h] with u hu hu' using hu.2.trans hu'.2.symm)
    rw [this.deriv_eq, deriv_add_const]
  have hLd : Differentiable ℂ L := fun z => by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hF z)
    have hd : DifferentiableOn ℂ (F z) (Metric.ball z ε) := fun u hu =>
      (hball u hu).1.differentiableWithinAt
    refine ((hd.deriv Metric.isOpen_ball).differentiableAt
      (Metric.ball_mem_nhds z hε)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds z hε] with u hu
    exact (hLeq u (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) hball)).symm
  -- periodic, so constant
  have hper : ∀ z z', p z = p z' → L z = L z' := fun z z' h => by
    have hshift : Tendsto (fun u => u + (z - z')) (𝓝 z') (𝓝 z) := by
      simpa using ((continuous_add_const (z - z')).tendsto z')
    rw [← hLeq z' (F' := fun u => F z (u + (z - z'))) (by
      filter_upwards [hshift.eventually (hF z)] with u hu
      refine ⟨hu.1.comp u (differentiableAt_id.add_const _), hu.2.trans ?_⟩
      exact congrArg e.toEquiv (hp.apply_add h.symm)), deriv_comp_add_const, add_sub_cancel]
  obtain ⟨c, hc⟩ := hLd.exists_eq_const_of_bounded (hp.bounded_of_periodic hLd.continuous hper)
  have hset : {z | G z = p' (c * z)} = univ := by
    refine IsClopen.eq_univ ⟨isClosed_eq hGd.continuous
      (hp'.mdifferentiable.continuous.comp (continuous_const.mul continuous_id)), ?_⟩ ⟨0, by
        simpa [hG] using h0⟩
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    obtain ⟨F', hF'z, hF'⟩ := hlift z (c * z) (Eq.symm hz)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hF'
    have hder : ∀ u ∈ Metric.ball z ε, HasDerivAt (fun u => F' u - c * u) 0 u := fun u hu => by
      have h1 : HasDerivAt F' c u := by
        rw [← show deriv F' u = c by
          rw [hLeq u (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) hball), hc]
          rfl]
        exact (hball u hu).1.hasDerivAt
      exact (h1.fun_sub ((hasDerivAt_id' u).const_mul c)).congr_deriv (by simp)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z hε) fun u hu => ?_
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z ε).isPreconnected
      (fun u hu => (hder u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hder u hu).deriv) hu (Metric.mem_ball_self hε)
    show G u = p' (c * u)
    rw [← (hball u hu).2]
    congr 1
    simp only [hF'z, sub_self] at hconst
    linear_combination hconst
  have heq : ∀ z, G z = p' (c * z) := fun z => by
    have : z ∈ {z | G z = p' (c * z)} := hset ▸ mem_univ z
    exact this
  refine ⟨c, fun hc0 => ?_, heq⟩
  obtain ⟨P, h0P, hP, -⟩ := hp.exists_localInverse 0
  obtain ⟨u, hu, hu0⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_mem_set.2 (P.open_source.mem_nhds h0P))).and
      (eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {(0 : ℂ)}ᶜ))).exists
  refine hu0 (P.injOn hu h0P (e.toEquiv.injective ?_))
  rw [hP]
  show G u = G 0
  rw [heq, heq, hc0, zero_mul, zero_mul]

variable {n : ℕ} {τ τ' : ℂ} {a a' : Fin n → ℂ} {C C' : StableNodalCurve 1 n}

/-- The curve is smooth and a torus with modulus `τ` whose marks are the images of the `a j`. -/
def IsPointedTorus (τ : ℂ) (a : Fin n → ℂ) (C : StableNodalCurve 1 n) : Prop :=
  C.nodes = 0 ∧ ∃ p : ℂ → C.carrier, IsTorusMap τ p ∧ ∀ j, C.mark j = p (a j)

/-- **Pointed tori exist.** -/
theorem exists_isPointedTorus (hn : 0 < n) (hτ : 0 < τ.im)
    (ha : ∀ i j, (∃ m k : ℤ, a j - a i = m + k * τ) → i = j) :
    ∃ C, IsPointedTorus τ a C := by
  obtain ⟨X, i₁, i₂, i₃, i₄, p, hp⟩ := exists_isTorusMap_torus hτ.ne'
  have : ConnectedSpace X := hp.surjective.connectedSpace hp.mdifferentiable.continuous
  have hinj : Injective fun j => p (a j) := fun i j h => ha i j ((hp.eq_iff _ _).1 h)
  obtain ⟨C, e, hC, hm⟩ := exists_smooth_of_connected (n := n) hp.genus_eq_one (by omega)
    (fun j => p (a j)) hinj
  refine ⟨C, hC, e.toEquiv ∘ p,
    ⟨e.mdifferentiable_toFun.comp hp.mdifferentiable,
      (biholHomeomorph e).isLocalHomeomorph.comp hp.isLocalHomeomorph,
      e.toEquiv.surjective.comp hp.surjective,
      fun z z' => e.toEquiv.injective.eq_iff.trans (hp.eq_iff z z')⟩, fun j => hm j⟩

/-- **A smooth curve of genus one is a pointed torus**, a chosen mark at the origin. -/
theorem exists_isPointedTorus_of_smooth (C : StableNodalCurve 1 n) (hC : C.nodes = 0) (i : Fin n) :
    ∃ τ : ℂ, 0 < τ.im ∧ ∃ a : Fin n → ℂ, a i = 0 ∧ IsPointedTorus τ a C := by
  have := C.compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  obtain ⟨τ, hτ, p, hp0, hp⟩ :=
    exists_isTorusMap_of_genus_eq_one (genus_carrier_of_nodes_eq_zero hC) (C.mark i)
  choose a ha using fun j => hp.surjective (C.mark j)
  classical
  refine ⟨τ, hτ, Function.update a i 0, Function.update_self i 0 a, hC, p, hp, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, hp0]
  · rw [Function.update_of_ne hj, ha]

/-- A pointed torus presents its curve. -/
theorem IsPointedTorus.nodePairs_eq (h : IsPointedTorus τ a C) : C.nodePairs = ∅ :=
  nodePairs_eq_empty h.1

/-- The map between two tori with the same periods, and its action on the torus maps. -/
theorem exists_biholomorph_of_isTorusMap {p : ℂ → X} {p' : ℂ → Y} (hp : IsTorusMap τ p)
    (hp' : IsTorusMap τ p') :
    ∃ e : RiemannSurface.Biholomorph X Y, ∀ z, e.toEquiv (p z) = p' z := by
  have key : ∀ {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
      [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {p : ℂ → X} {p' : ℂ → Y}
      (hp : IsTorusMap τ p) (_ : IsTorusMap τ p'), ∃ f : X → Y,
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ ∀ z, f (p z) = p' z := by
    intro X Y _ _ _ _ _ _ p p' hp hp'
    have hwd : ∀ z z', p z = p z' → p' z = p' z' := fun z z' h =>
      (hp'.eq_iff z z').2 ((hp.eq_iff z z').1 h)
    have hf : ∀ z, p' (surjInv hp.surjective (p z)) = p' z := fun z =>
      hwd _ _ (surjInv_eq hp.surjective _)
    refine ⟨fun x => p' (surjInv hp.surjective x), fun x => ?_, hf⟩
    obtain ⟨z, rfl⟩ := hp.surjective x
    obtain ⟨P, hz, hP, hPd⟩ := hp.exists_localInverse z
    have hmem : p z ∈ P.target := hP ▸ P.map_source hz
    refine ((hp'.mdifferentiable _).comp _ ((hPd _ hmem).mdifferentiableAt
      (P.open_target.mem_nhds hmem))).congr_of_eventuallyEq ?_
    filter_upwards [P.open_target.mem_nhds hmem] with y hy
    exact hwd _ _ ((surjInv_eq hp.surjective y).trans (by rw [← hP, P.right_inv hy]))
  obtain ⟨f, hfd, hf⟩ := key hp hp'
  obtain ⟨g, hgd, hg⟩ := key hp' hp
  refine ⟨{ toEquiv :=
              { toFun := f, invFun := g, left_inv := fun x => ?_, right_inv := fun y => ?_ }
            mdifferentiable_toFun := hfd, mdifferentiable_invFun := hgd }, hf⟩
  · obtain ⟨z, rfl⟩ := hp.surjective x
    rw [hf, hg]
  · obtain ⟨z, rfl⟩ := hp'.surjective y
    rw [hg, hf]

/-- **The modulus and the points determine the class.** -/
theorem IsPointedTorus.mk_eq (h : IsPointedTorus τ a C) (h' : IsPointedTorus τ a C') :
    StableNodalCurve.Moduli.mk C = StableNodalCurve.Moduli.mk C' := by
  obtain ⟨p, hp, hm⟩ := h.2
  obtain ⟨p', hp', hm'⟩ := h'.2
  obtain ⟨e, he⟩ := exists_biholomorph_of_isTorusMap hp hp'
  exact mk_eq_mk_iff.2 ⟨e, isNodalIso_of_equiv (finCongr (h.1.trans h'.1.symm))
    (fun k => (Fin.cast h.1 k).elim0) fun j => by rw [hm', hm, he]⟩

omit [RiemannSurface Y] in
/-- A multiplication carrying periods to periods and a translation carry torus maps to torus
maps. -/
theorem isTorusMap_comp_affine {p' : ℂ → Y} (hp' : IsTorusMap τ' p') {c : ℂ}
    (hc : MapsPeriods c τ τ') (v : ℂ) : IsTorusMap τ fun z => p' (c * z + v) := by
  let A : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ c hc.1).trans (Homeomorph.addRight v)
  refine ⟨hp'.mdifferentiable.comp (mdifferentiable_iff_differentiable.2
      ((differentiable_id.const_mul c).add_const v)),
    hp'.isLocalHomeomorph.comp A.isLocalHomeomorph, hp'.surjective.comp A.surjective,
    fun z z' => ?_⟩
  rw [hp'.eq_iff, show c * z' + v - (c * z + v) = c * (z' - z) by ring]
  exact hc.2 _

/-- **Multiplying and translating the plane**: the points of a pointed torus in new coordinates. -/
theorem IsPointedTorus.comp_affine (h : IsPointedTorus τ' a' C) {c : ℂ}
    (hc : MapsPeriods c τ τ') (v : ℂ) (ha : ∀ j, IsPeriod τ' (c * a j + v - a' j)) :
    IsPointedTorus τ a C := by
  obtain ⟨p, hp, hm⟩ := h.2
  exact ⟨h.1, _, isTorusMap_comp_affine hp hc v, fun j =>
    (hm j).trans ((hp.eq_iff _ _).2 (ha j))⟩

/-- **Isomorphic pointed tori differ by a multiplication**, a common mark being at the origins. -/
theorem IsPointedTorus.exists_mul_of_mk_eq (h : IsPointedTorus τ a C)
    (h' : IsPointedTorus τ' a' C')
    (he : StableNodalCurve.Moduli.mk C = StableNodalCurve.Moduli.mk C')
    {i : Fin n} (hi : a i = 0) (hi' : a' i = 0) :
    ∃ c : ℂ, MapsPeriods c τ τ' ∧ ∀ j, IsPeriod τ' (c * a j - a' j) := by
  obtain ⟨p, hp, hm⟩ := h.2
  obtain ⟨p', hp', hm'⟩ := h'.2
  obtain ⟨e, hee⟩ := mk_eq_mk_iff.1 he
  have hmark : ∀ j, e.toEquiv (p (a j)) = p' (a' j) := fun j => by
    rw [← hm, ← hm']
    exact (hee.2 j).symm
  have := C.compactSpace
  obtain ⟨c, hc0, hc⟩ := exists_mul_of_biholomorph hp hp' e (by simpa [hi, hi'] using hmark i)
  refine ⟨c, ⟨hc0, fun z => ?_⟩, fun j => (hp'.eq_iff _ _).1 ((hmark j).symm.trans (hc _))⟩
  have h1 : p' 0 = p' (c * z) ↔ p 0 = p z := by
    rw [← hc, show p' 0 = e.toEquiv (p 0) by rw [hc, mul_zero]]
    exact e.toEquiv.injective.eq_iff
  rw [hp'.eq_iff, hp.eq_iff, sub_zero, sub_zero] at h1
  exact h1

/-- A multiplication is determined by its effect on a torus. -/
theorem IsTorusMap.eq_of_forall_apply_mul {p : ℂ → X} (hp : IsTorusMap τ p) {c c' : ℂ}
    (h : ∀ z, p (c * z) = p (c' * z)) : c = c' := by
  obtain ⟨P, h0P, hP, -⟩ := hp.exists_localInverse 0
  have t : ∀ b : ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), b * z ∈ P.source := fun b =>
    ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero b)).eventually
      (P.open_source.mem_nhds h0P)
  obtain ⟨z, ⟨h₁, h₂⟩, hz0⟩ := ((eventually_nhdsWithin_of_eventually_nhds ((t c).and (t c'))).and
    (eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {(0 : ℂ)}ᶜ))).exists
  exact mul_right_cancel₀ hz0 (P.injOn h₁ h₂ (by rw [hP]; exact h z))

/-- **The automorphisms of a pointed torus** with a mark at the origin. -/
theorem IsPointedTorus.automorphismCount_eq (h : IsPointedTorus τ a C) {i : Fin n} (hi : a i = 0) :
    C.automorphismCount =
      Nat.card {c : ℂ // MapsPeriods c τ τ ∧ ∀ j, IsPeriod τ (c * a j - a j)} := by
  obtain ⟨p, hp, hm⟩ := h.2
  have := C.compactSpace
  have hF : ∀ e : {e : RiemannSurface.Biholomorph C.carrier C.carrier //
      ∀ j, e.toEquiv (C.mark j) = C.mark j},
      ∃ c : ℂ, (MapsPeriods c τ τ ∧ ∀ j, IsPeriod τ (c * a j - a j)) ∧
        ∀ z, e.1.toEquiv (p z) = p (c * z) := fun e => by
    have h0 : e.1.toEquiv (p 0) = p 0 := by rw [← hi, ← hm]; exact e.2 i
    obtain ⟨c, hc0, hc⟩ := exists_mul_of_biholomorph hp hp e.1 h0
    refine ⟨c, ⟨⟨hc0, fun z => ?_⟩, fun j => ?_⟩, hc⟩
    · have h1 : p 0 = p (c * z) ↔ p 0 = p z := by
        rw [← hc]
        conv_lhs => rw [← h0]
        exact e.1.toEquiv.injective.eq_iff
      rw [hp.eq_iff, hp.eq_iff, sub_zero, sub_zero] at h1
      exact h1
    · refine (hp.eq_iff _ _).1 ?_
      rw [← hc, ← hm, e.2]
  choose c hc hcp using hF
  refine Nat.card_congr (Equiv.ofBijective (fun e => ⟨c e, hc e⟩) ⟨fun e e' hee => ?_, ?_⟩)
  · refine Subtype.ext (biholomorph_toEquiv_injective (Equiv.ext fun x => ?_))
    obtain ⟨z, rfl⟩ := hp.surjective x
    rw [hcp, hcp, show c e = c e' from congrArg Subtype.val hee]
  · rintro ⟨d, hd, hda⟩
    obtain ⟨e, he⟩ := exists_biholomorph_of_isTorusMap hp (isTorusMap_comp_affine hp hd 0)
    simp only [add_zero] at he
    refine ⟨⟨e, fun j => ?_⟩, Subtype.ext ?_⟩
    · rw [hm, he]
      exact ((hp.eq_iff _ _).2 (hda j)).symm
    · refine hp.eq_of_forall_apply_mul fun z => ?_
      rw [← hcp, ← he]

/-- **Forgetting the last point** of a pointed torus. -/
theorem IsPointedTorus.isStabilisation {C₁ : StableNodalCurve 1 (n + 1)} {b : Fin (n + 1) → ℂ}
    (h : IsPointedTorus τ b C₁) (h' : IsPointedTorus τ (b ∘ Fin.castSucc) C) :
    C₁.IsStabilisation C := by
  obtain ⟨p, hp, hm⟩ := h.2
  obtain ⟨p', hp', hm'⟩ := h'.2
  obtain ⟨e, he⟩ := exists_biholomorph_of_isTorusMap hp' hp
  refine ⟨e.toEquiv, e.mdifferentiable_toFun, (biholHomeomorph e).isOpenEmbedding,
    Or.inl ⟨e.toEquiv.surjective, ?_, fun j => ?_⟩⟩
  · rw [h.nodePairs_eq, h'.nodePairs_eq, image_empty]
  · rw [hm, hm', he]
    rfl

/-- **Relabelling** a pointed torus permutes the points. -/
theorem IsPointedTorus.relabel (h : IsPointedTorus τ a C) (σ : Equiv.Perm (Fin n)) :
    ∃ D, relabelMap 1 σ (StableNodalCurve.Moduli.mk C) = StableNodalCurve.Moduli.mk D ∧
      IsPointedTorus τ (fun j => a (σ.symm j)) D := by
  obtain ⟨p, hp, hm⟩ := h.2
  obtain ⟨D, hD, e, he, hme⟩ := exists_presented_relabelMap (isPresented_self C) σ
  refine ⟨D, hD, by rw [← ncard_nodePairs, ← he, h.nodePairs_eq, image_empty, ncard_empty],
    e.toEquiv ∘ p, ⟨e.mdifferentiable_toFun.comp hp.mdifferentiable,
      (biholHomeomorph e).isLocalHomeomorph.comp hp.isLocalHomeomorph,
      e.toEquiv.surjective.comp hp.surjective,
      fun z z' => e.toEquiv.injective.eq_iff.trans (hp.eq_iff z z')⟩, fun j => ?_⟩
  rw [hme]
  exact congrArg e.toEquiv (hm _)

end StableMappingClass.Moduli
