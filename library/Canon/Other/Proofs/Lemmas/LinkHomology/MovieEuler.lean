import Canon.Other.Proofs.Lemmas.Knot.Cobordism.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie

/-!
# The degree of a movie is an Euler characteristic

Along a movie the Euler characteristic of the swept surface below the time grows by the degree,
so a representation's movie has the Euler characteristic of its cobordism as degree.

## Main results

* `LinkHomology.Movie.hasEulerChar_below`.
* `LinkCobordism.Representation.degree_eq_eulerCharacteristic`.
-/

noncomputable section

open Set

namespace Canon

namespace LinkHomology

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A step changes the Euler characteristic below by its degree. -/
theorem MovieStep.hasEulerChar_below {D D' : LinkDiagram} {L L' : Link} {a b : ℝ}
    {V : D.Drawing L} {V' : D'.Drawing L'} (step : MovieStep D D')
    (h : step.IsSweptOut T a b V V') (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {χ : ℤ}
    (hχ : HasEulerChar (T.below a) χ) : HasEulerChar (T.below b) (χ + step.degree) := by
  cases step with
  | relabel M =>
    obtain ⟨γ, -⟩ := h
    simpa [MovieStep.degree] using γ.hasEulerChar_below hχ
  | move m =>
    obtain ⟨_, _, ⟨-, γ, -⟩, -⟩ := h
    simpa [MovieStep.degree] using γ.hasEulerChar_below hχ
  | unmove m =>
    obtain ⟨_, _, ⟨-, γ, -⟩, -⟩ := h
    simpa [MovieStep.degree] using γ.hasEulerChar_below hχ
  | birth D =>
    obtain ⟨⟨hs, -⟩, -, centre, radius, hh, hmiss, -, -⟩ := h
    exact hh.hasEulerChar_below_birth hs ha hab hb hmiss hχ
  | death D =>
    obtain ⟨⟨hs, -⟩, -, centre, radius, hh, -, -, hin⟩ := h
    exact hh.hasEulerChar_below_death hs ha hab hb _
      (fun s ↦ le_of_lt (show _ < radius ^ 2 from hin s)) hχ
  | saddle D band =>
    obtain ⟨⟨hs, -⟩, centre, radius, hh, -, -, harcs, -⟩ := h
    obtain ⟨p, q, -, -, hp, hq, -, -, hne, hall⟩ := harcs
    exact hh.hasEulerChar_below_saddle hs ha hab hb
      ⟨mem_iUnion.2 ⟨p.1, p.2, rfl⟩, le_of_lt (show _ < radius ^ 2 from hp)⟩
      ⟨mem_iUnion.2 ⟨q.1, q.2, rfl⟩, le_of_lt (show _ < radius ^ 2 from hq)⟩ hne hall hχ

/-- A movie changes the Euler characteristic below by its degree. -/
theorem Movie.hasEulerChar_below {D : LinkDiagram} {L : Link} {a : ℝ} {V : D.Drawing L}
    {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'} (m : Movie T a V b V')
    (ha : 0 ≤ a) {χ : ℤ} (hχ : HasEulerChar (T.below a) χ) :
    a ≤ b ∧ (b ≤ 1 → HasEulerChar (T.below b) (χ + m.degree)) := by
  induction m with
  | nil V => exact ⟨le_rfl, fun _ ↦ by simpa [Movie.degree] using hχ⟩
  | cons init step lt _ hswept ih =>
    obtain ⟨hle, hinit⟩ := ih ha hχ
    refine ⟨hle.trans lt.le, fun hb ↦ ?_⟩
    rw [Movie.degree, ← add_assoc]
    exact step.hasEulerChar_below hswept (ha.trans hle) lt hb (hinit (lt.le.trans hb))

end LinkHomology

namespace LinkCobordism

variable {L₀ L₁ : Link} {S : LinkCobordism L₀ L₁}

/-- The degree of the movie of a representation is the Euler characteristic of the cobordism. -/
theorem Representation.degree_eq_eulerCharacteristic (J : S.Representation) :
    J.movie.degree = eulerCharacteristic S.carrier := by
  obtain ⟨F, hF, hG, -, -, -, himg, -⟩ := J.isotopic
  let e : SpaceTime ≃ₜ SpaceTime :=
    { toEquiv := F 1
      continuous_toFun := hF.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hG.continuous.comp (continuous_const.prodMk continuous_id) }
  have h := (J.movie.hasEulerChar_below le_rfl J.sweptSurface.hasEulerChar_below_zero).2 le_rfl
  have hbelow : J.sweptSurface.below 1 = e '' S.carrier := by
    refine (Set.ext fun q ↦ ⟨fun hq ↦ hq.1, fun hq ↦ ⟨hq, (J.sweptSurface.mem_slab q hq).2⟩⟩ :
      J.sweptSurface.below 1 = J.sweptSurface.carrier).trans himg.symm
  rw [(h.of_homeomorph ((Homeomorph.setCongr hbelow).trans
    (e.image S.carrier).symm)).eulerCharacteristic_eq, zero_add]

end LinkCobordism

end Canon

end
