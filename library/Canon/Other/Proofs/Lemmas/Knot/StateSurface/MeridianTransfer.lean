import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Slope
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The meridian of a tube moved to one round loop about the knot

If a surface is a ray in every disc of a tube about a knot, a loop of the surface less the knot
that is homotopic to a multiple of a meridian of the tube can be moved along the surface to a
point of one chosen disc, and the meridian there to a round loop in coordinates of a transversal
plane. So the meridian condition for the tube follows from the one for the round loops at one
point of the surface.

## Main results

* `Canon.StateSurface.exists_loop_homotopic_meridian`
* `Canon.StateSurface.eq_zero_of_roundLoops`
-/

noncomputable section

open Set Topology
open scoped Real unitInterval

namespace Canon.StateSurface

/-- A loop that is homotopic to a turned meridian over one point of a graph gives one that is
homotopic to the meridian over any point joined to it. -/
theorem exists_loop_homotopic_meridian {A E Y : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [TopologicalSpace Y] (ι : C(E, Y)) (G : C(A × Circle, Y)) (r : C(A, E)) (u : C(A, Circle))
    (hr : ∀ a, ι (r a) = G (a, u a)) (j : ℤ) {a₀ a : A} (hA : Joined a₀ a) (γ : Path (r a) (r a))
    (δ : Path (ι (r a)) (ι (r a))) (hδ : ∀ t, δ t = G (a, u a * Circle.exp (2 * π * j * t)))
    (h : (γ.map ι.continuous).Homotopic δ) :
    ∃ γ₀ : Path (r a₀) (r a₀), ∀ δ₀ : Path (ι (r a₀)) (ι (r a₀)),
      (∀ t, δ₀ t = G (a₀, u a₀ * Circle.exp (2 * π * j * t))) →
        (γ₀.map ι.continuous).Homotopic δ₀ := by
  obtain ⟨c⟩ := hA
  refine ⟨(c.map r.continuous).trans (γ.trans (c.map r.continuous).symm), fun δ₀ hδ₀ => ?_⟩
  have hexp : ∀ x : ℝ, Circle.exp (2 * π * j * x) = Circle.exp (2 * π * (j * x)) := fun x => by
    rw [mul_assoc]
  have hj : Circle.exp (2 * π * (j : ℝ)) = 1 := Circle.exp_eq_one.2 ⟨j, by ring⟩
  let Ψ : C(ℝ × ℝ, Y) := ⟨fun p => G (c.extend p.1, u (c.extend p.1) * Circle.exp (2 * π * p.2)),
    by fun_prop⟩
  -- along the graph and round, against round at the first point
  let top : Path ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (j : ℝ)) :=
    ⟨⟨fun t => (0, j * t), by fun_prop⟩, by simp, by simp⟩
  let go : Path ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) :=
    ⟨⟨fun t => ((t : ℝ), 0), by fun_prop⟩, by simp, by simp⟩
  let round : Path ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (j : ℝ)) :=
    ⟨⟨fun t => (1, j * t), by fun_prop⟩, by simp, by simp⟩
  let back : Path ((1 : ℝ), (j : ℝ)) ((0 : ℝ), (j : ℝ)) :=
    ⟨⟨fun t => (1 - t, (j : ℝ)), by fun_prop⟩, by simp, by simp⟩
  have hW := (SimplyConnectedSpace.paths_homotopic (go.trans (round.trans back)) top).map Ψ
  have hgo : ∀ t : I, Ψ (go t) = ι (r (c t)) := fun t => by
    simp only [Ψ, go, ContinuousMap.coe_mk, Path.coe_mk', c.extend_apply t.2, Subtype.coe_eta]
    simp [hr]
  have hround : ∀ t : I, Ψ (round t) = δ t := fun t => by
    rw [hδ]
    simp only [Ψ, round, ContinuousMap.coe_mk, Path.coe_mk', Path.extend_one, hexp]
  have hback : ∀ t : I, Ψ (back t) = ι (r (c (unitInterval.symm t))) := fun t => by
    have e : (1 - (t : ℝ)) = ((unitInterval.symm t : I) : ℝ) := rfl
    simp only [Ψ, back, ContinuousMap.coe_mk, Path.coe_mk', e,
      c.extend_apply (unitInterval.symm t).2, Subtype.coe_eta, hj, mul_one]
    exact (hr _).symm
  have htop : ∀ t : I, Ψ (top t) = δ₀ t := fun t => by
    rw [hδ₀]
    simp only [Ψ, top, ContinuousMap.coe_mk, Path.coe_mk', Path.extend_zero, hexp]
  have e₀ : ι (r a₀) = Ψ (0, 0) := by
    rw [← δ₀.source, ← htop 0]; simp [top]
  have e₁ : ι (r a₀) = Ψ (0, (j : ℝ)) := by
    rw [← δ₀.target, ← htop 1]; simp [top]
  obtain ⟨H⟩ := hW
  have h1 : Path.Homotopic ((c.map r.continuous).map ι.continuous |>.trans
      (δ.trans ((c.map r.continuous).map ι.continuous).symm)) δ₀ := by
    refine ⟨{
      toFun := fun q => H q
      continuous_toFun := map_continuous H
      map_zero_left := fun t => ?_
      map_one_left := fun t => (H.apply_one t).trans (htop t)
      prop' := fun s t ht => ?_ }⟩
    · refine (H.apply_zero t).trans ?_
      simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs
      · exact hgo _
      · exact hround _
      · exact hback _
    · refine (H.prop' s t ht).trans ?_
      simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply]
      rcases ht with rfl | ht
      · simpa using e₀.symm
      · rw [mem_singleton_iff.1 ht]
        simpa using e₁.symm
  refine Path.Homotopic.trans ?_ h1
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  exact (Path.Homotopic.refl _).hcomp (h.hcomp (Path.Homotopic.refl _))

variable {K : Knot} {S : Set ((ℝ × ℝ) × ℝ)}

/-- The meridian condition for a tube in whose discs the surface is a ray follows from that for
the round loops at one point of the surface: a loop of the surface less the knot based there that
is homotopic, off the knot, to a loop running `j` times round in a transversal plane forces
`j = 0`. -/
theorem eq_zero_of_roundLoops {τ : SolidTorus → SphereThree} (hK : tubeCore τ = K.1.sphereImage)
    {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2)) {u : C(Circle, Circle)}
    (hray : ∀ (z : Circle) (w : ℂ), ‖w‖ < 2 →
      (f (z, w) ∈ planeHeightToSphere '' S ↔ w = ‖w‖ * (u z : ℂ)))
    (z₀ : Circle) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) (Φ : C(ℂ, (ℝ × ℝ) × ℝ)) (x₀ : ℂ)
    (ρ : C(Circle, ℝ)) (hρ : ρ 1 = 1)
    (hfib : ∀ v : Circle, f (z₀, r * ((u z₀ * v : Circle) : ℂ)) =
      planeHeightToSphere (Φ ((ρ v : ℂ) * v * x₀)))
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Circle,
      planeHeightHomeomorph (Φ ((((1 - s) * ρ v + s : ℝ) : ℂ) * v * x₀)) ∉ K.1.image)
    (hmodel : ∀ (j : ℤ) (q : (S \ planeHeightHomeomorph ⁻¹' K.1.image : Set ((ℝ × ℝ) × ℝ)))
      (γ : Path q q) (δ : Path (sdiffToComplement K S q) (sdiffToComplement K S q)),
      (q : (ℝ × ℝ) × ℝ) = Φ x₀ →
      (∀ t, (δ t : EuclideanSpace ℝ (Fin 3)) =
        planeHeightHomeomorph (Φ ((Circle.exp (2 * π * j * t) : ℂ) * x₀))) →
      (γ.map (sdiffToComplement K S).continuous).Homotopic δ → j = 0) :
    ∀ (j : ℤ) (z : (S \ planeHeightHomeomorph ⁻¹' K.1.image : Set ((ℝ × ℝ) × ℝ)))
      (γ : Path z z)
      (δ : Path (K.1.complementMap (sdiffToComplement K S z))
        (K.1.complementMap (sdiffToComplement K S z))) (p : Torus),
      (∀ t, (δ t : SphereThree) = τ (SolidTorus.boundaryMap
        (p.1, p.2 * Circle.exp (2 * π * j * t)))) →
      (γ.map (K.1.complementMap.comp (sdiffToComplement K S)).continuous).Homotopic δ → j = 0 := by
  intro j z γ δ p hδ hγδ
  let ι := K.1.complementMap.comp (sdiffToComplement K S)
  have hnorm : ∀ (a : (Circle × Ioo (0 : ℝ) 2)) (v : Circle),
      ‖((a.2 : ℝ) : ℂ) * v‖ = a.2 := fun a v => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg a.2.2.1.le]
  have hcore : ∀ (a : (Circle × Ioo (0 : ℝ) 2)) (v : Circle), f (a.1,
      ((a.2 : ℝ) : ℂ) * v) ∈ (K.1.sphereImage)ᶜ := by
    intro a v hmem
    rw [← hK] at hmem
    obtain ⟨w, hw⟩ := hmem
    simp only [Function.comp_apply, hfτ] at hw
    have e := congrArg Prod.snd (hf.injective hw)
    have := congrArg norm e
    rw [hnorm] at this
    exact a.2.2.1.ne ((norm_zero (E := ℂ)).symm.trans this)
  let G : C((Circle × Ioo (0 : ℝ) 2) × Circle, ↥(K.1.sphereImage)ᶜ) := ⟨fun p => ⟨_, hcore p.1 p.2⟩,
    (hf.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hS : ∀ a : (Circle × Ioo (0 : ℝ) 2), f (a.1,
      ((a.2 : ℝ) : ℂ) * u a.1) ∈ planeHeightToSphere '' S := fun a => by
    rw [hray _ _ (by rw [hnorm]; exact a.2.2.2), hnorm]
  choose ra hraS hra using hS
  have hraK : ∀ a, ra a ∉ planeHeightHomeomorph ⁻¹' K.1.image := fun a h =>
    hcore a (u a.1) (hra a ▸ planeHeightToSphere_mem_sphereImage_iff.2 h)
  let R : C((Circle × Ioo (0 : ℝ) 2),
      (S \ planeHeightHomeomorph ⁻¹' K.1.image : Set ((ℝ × ℝ) × ℝ))) :=
    ⟨fun a => ⟨ra a, hraS a, hraK a⟩, Continuous.subtype_mk (by
      rw [isOpenEmbedding_planeHeightToSphere.isEmbedding.continuous_iff]
      exact (hf.continuous.comp (by fun_prop)).congr fun a => (hra a).symm) _⟩
  have hR : ∀ a, ι (R a) = G (a, u a.1) := fun a => Subtype.ext (hra a)
  -- the base point is on the graph
  let a : (Circle × Ioo (0 : ℝ) 2) := (p.1, ⟨1, one_pos, one_lt_two⟩)
  have hp : p.2 = u p.1 := by
    have h0 := hδ 0
    rw [δ.source] at h0
    simp only [Icc.coe_zero, mul_zero, Circle.exp_zero, mul_one] at h0
    have hz : f (p.1, ((p.2 : Circle) : ℂ)) ∈ planeHeightToSphere '' S := by
      have : τ (SolidTorus.boundaryMap p) = f (p.1, ((p.2 : Circle) : ℂ)) := hfτ _
      rw [← this, ← h0]
      exact ⟨_, z.2.1, rfl⟩
    rw [hray _ _ (by rw [Circle.norm_coe]; exact one_lt_two), Circle.norm_coe,
      Complex.ofReal_one, one_mul] at hz
    exact Subtype.ext hz
  have hz : z = R a := by
    refine Subtype.ext (isOpenEmbedding_planeHeightToSphere.injective ?_)
    have h0 := hδ 0
    rw [δ.source] at h0
    refine h0.trans ?_
    rw [hfτ]
    refine Eq.trans ?_ (hra a).symm
    simp [a, hp, SolidTorus.boundaryMap]
  subst hz
  have hδ' : ∀ t, δ t = G (a, u a.1 * Circle.exp (2 * π * j * t)) := fun t => by
    refine Subtype.ext ((hδ t).trans ?_)
    rw [hfτ]
    simp [G, a, hp, SolidTorus.boundaryMap]
  let a₀ : (Circle × Ioo (0 : ℝ) 2) := (z₀, ⟨r, hr⟩)
  have hA : Joined a₀ a := by
    have : PathConnectedSpace (Ioo (0 : ℝ) 2) :=
      isPathConnected_iff_pathConnectedSpace.1 ((convex_Ioo _ _).isPathConnected ⟨1, by simp⟩)
    exact PathConnectedSpace.joined _ _
  obtain ⟨γ₀, hγ₀⟩ := exists_loop_homotopic_meridian ι G R
    (u.comp ⟨Prod.fst, continuous_fst⟩) hR j hA γ δ hδ' hγδ
  have hexp : ∀ x : ℝ, x = 0 ∨ x = 1 → Circle.exp (2 * π * j * x) = 1 := by
    rintro x (rfl | rfl)
    exacts [by simp, Circle.exp_eq_one.2 ⟨j, by ring⟩]
  have hq : (R a₀ : (ℝ × ℝ) × ℝ) = Φ x₀ := by
    refine isOpenEmbedding_planeHeightToSphere.injective ((hra a₀).trans ?_)
    have := hfib 1
    rw [mul_one, hρ, Complex.ofReal_one, Circle.coe_one, one_mul, one_mul] at this
    exact this
  -- round at the chosen point
  let P : ℝ → ℝ → (ℝ × ℝ) × ℝ := fun s t =>
    Φ ((((1 - s) * ρ (Circle.exp (2 * π * j * t)) + s : ℝ) : ℂ) *
      Circle.exp (2 * π * j * t) * x₀)
  have hP : ∀ s x : ℝ, (x = 0 ∨ x = 1) → P s x = Φ x₀ := fun s x hx => by
    simp only [P, hexp x hx, hρ, Circle.coe_one]; simp
  let δ₁ : Path (sdiffToComplement K S (R a₀)) (sdiffToComplement K S (R a₀)) :=
    { toFun := fun t => ⟨planeHeightHomeomorph (P 0 t),
        hoff 0 (by simp) (Circle.exp (2 * π * j * t))⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        simp only [P]
        fun_prop
      source' := Subtype.ext (congrArg planeHeightHomeomorph ((hP 0 _ (by simp)).trans hq.symm))
      target' := Subtype.ext (congrArg planeHeightHomeomorph ((hP 0 _ (by simp)).trans hq.symm)) }
  have h1 := hγ₀ (δ₁.map K.1.complementMap.continuous) fun t => by
    refine Subtype.ext (Eq.trans ?_ (hfib (Circle.exp (2 * π * j * t))).symm)
    show planeHeightToSphere (P 0 t) = _
    simp [P]
  have h2 : (γ₀.map (sdiffToComplement K S).continuous).Homotopic δ₁ :=
    Path.Homotopic.Quotient.eq.1 ((K.1.bijective_map_complementMap _).1
      (Path.Homotopic.Quotient.eq.2 h1))
  let δ₂ : Path (sdiffToComplement K S (R a₀)) (sdiffToComplement K S (R a₀)) :=
    { toFun := fun t => ⟨planeHeightHomeomorph (P 1 t),
        hoff 1 (by simp) (Circle.exp (2 * π * j * t))⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        simp only [P]
        fun_prop
      source' := Subtype.ext (congrArg planeHeightHomeomorph ((hP 1 _ (by simp)).trans hq.symm))
      target' := Subtype.ext (congrArg planeHeightHomeomorph ((hP 1 _ (by simp)).trans hq.symm)) }
  refine hmodel j (R a₀) γ₀ δ₂ hq (fun t => by simp [δ₂, P]) (h2.trans ⟨{
    toFun := fun q => ⟨planeHeightHomeomorph (P q.1 q.2),
      hoff q.1 q.1.2 (Circle.exp (2 * π * j * q.2))⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      simp only [P]
      fun_prop
    map_zero_left := fun t => rfl
    map_one_left := fun t => rfl
    prop' := fun s t ht => Subtype.ext (congrArg planeHeightHomeomorph ?_) }⟩)
  have ht' : (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
    rcases ht with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr (by rw [mem_singleton_iff.1 ht]; rfl)
  exact (hP _ _ ht').trans (hP 0 _ ht').symm

end Canon.StateSurface

end
