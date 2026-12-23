import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.OddSystem
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimpleLoopRoot

/-!
# The meridians as roots of the classes of slice circles

In the fundamental group of the surface each slice circle is, up to conjugation, the power of one
element of its edge whose exponent is that seen from either of its sides. A class of the core of a
band that is not one is no proper power, so two such exponents on one core are units.

## Main results

* `Canon.natAbs_eq_one_of_isLoopClass_zpow`
* `Canon.GraphThickening.exists_cutShellHom`
* `Canon.GraphThickening.SliceCircles.exists_roots`
-/

noncomputable section

open Set Function Topology
open scoped Manifold unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

/-- A class of the core of a band that is not one is no proper power. -/
theorem natAbs_eq_one_of_isLoopClass_zpow {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
    {b : ℝ × ℝ → S.carrier} (hb : IsAnnularBand (𝓡 2) b) {x : S.carrier}
    {d : FundamentalGroup S.carrier x} {m : ℤ} (h : IsLoopClass (d ^ m) (cls (bandEdge hb 0)))
    (h1 : d ^ m ≠ 1) : m.natAbs = 1 := by
  obtain ⟨r, hr⟩ := h
  induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
  set f := FundamentalGroup.fundamentalGroupMulEquivOfPath r
  set K := FundamentalGroup.fromPath (cls (bandEdge hb 0))
  have hf : f (FundamentalGroup.fromPath (((cls r).trans (cls (bandEdge hb 0))).trans
      (cls r).symm)) = K := by
    change (cls r).symm.trans ((((cls r).trans (cls (bandEdge hb 0))).trans (cls r).symm).trans
      (cls r)) = cls (bandEdge hb 0)
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  obtain ⟨m', hm', hK⟩ : ∃ m' : ℤ, m'.natAbs = m.natAbs ∧ f d ^ m' = K := by
    rcases hr with hr | hr
    · exact ⟨m, rfl, by rw [← map_zpow, hr, hf]⟩
    · exact ⟨-m, Int.natAbs_neg m, by rw [← map_zpow, zpow_neg, hr, hf]⟩
  rw [← hm']
  refine (hb.parallel 0).natAbs_eq_one_of_zpow_eq S.orientation (bandEdge hb 0) (fun t => rfl)
    (fun hK1 => h1 ?_) hK
  rcases hr with hr | hr
  · exact f.injective (by rw [hr, hf, map_one]; exact hK1)
  · exact inv_eq_one.1 (f.injective (by rw [hr, hf, map_one]; exact hK1))

namespace GraphThickening

/-- A class of an edge of a band is one of each edge on the same side, off the cores. -/
theorem isLoopClass_coreEdge_height {S : ClosedOrientedManifold 2} {ι : Type*}
    {e : ι → ℝ × ℝ → S.carrier} (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) {i : ι} {b : Bool} {u v : ℝ}
    (hu : 0 < coreSide b * u) (hv : 0 < coreSide b * v) {y : coreCompl e}
    {a : FundamentalGroup (coreCompl e) y}
    (h : IsLoopClass a (cls (coreEdge he hd i (right_ne_zero_of_mul hu.ne')))) :
    IsLoopClass a (cls (coreEdge he hd i (right_ne_zero_of_mul hv.ne'))) := by
  have hpos : ∀ s : I, 0 < coreSide b * ((1 - (s : ℝ)) * u + s * v) := fun s => by
    rw [mul_add, mul_left_comm, mul_left_comm _ (s : ℝ)]
    exact convex_Ioi (0 : ℝ) hu hv (sub_nonneg.2 s.2.2) s.2.1 (by ring)
  let F : C(ℝ × ℝ, coreCompl e) := ⟨fun q => ⟨e i (q.2,
      (1 - (projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ)) * u + projIcc (0 : ℝ) 1 zero_le_one q.1 * v),
      apply_mem_coreCompl he hd i (right_ne_zero_of_mul (hpos _).ne')⟩,
    Continuous.subtype_mk ((he i).contMDiff.continuous.comp (by fun_prop)) _⟩
  obtain ⟨s, hs⟩ := exists_transport_of_periodic F
    (fun w => Subtype.ext (by simpa [F] using (he i).periodic 0 _)) (a := ⟨_, _⟩) (b := ⟨_, _⟩)
    (Subtype.ext (by simp [F])) (Subtype.ext (by simp [F]))
    (coreEdge he hd i (right_ne_zero_of_mul hu.ne'))
    (coreEdge he hd i (right_ne_zero_of_mul hv.ne'))
    (fun t => Subtype.ext (by simp [F, coreEdge, pathInSet, bandEdge]))
    (fun t => Subtype.ext (by simp [F, coreEdge, pathInSet, bandEdge]))
  exact h.trans_loop s hs

variable {X : Type} [TopologicalSpace X] {T : GraphThickening X} {S : ClosedOrientedManifold 2}
  {p : C(S.carrier, T.shell)} {E : Finset (Fin T.edgeCount)}

/-- On a cut shell with a hole model some homomorphism to the group of two elements takes the
value minus one on exactly two given sides. -/
theorem exists_cutShellHom
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E)
    (x : T.cutShell (E : Set (Fin T.edgeCount))) (e₁ e₂ : Fin T.edgeCount × Bool)
    (h₁ : e₁.1 ∈ E) (h₂ : e₂.1 ∈ E) :
    ∃ ψ : FundamentalGroup (T.cutShell (E : Set (Fin T.edgeCount))) x →* Multiplicative (ZMod 2),
      ∀ e z, e.1 ∈ E → T.IsEndClass z e → ψ z =
        Multiplicative.ofAdd ((if e = e₁ then 1 else 0) + if e = e₂ then 1 else 0) := by
  classical
  obtain ⟨hconn, x₀, l, c, hc, hl, hend⟩ := hmodel
  have : PathConnectedSpace (T.cutShell (E : Set (Fin T.edgeCount))) :=
    isPathConnected_iff_pathConnectedSpace.1 hconn
  let v : Fin T.edgeCount × Bool → Multiplicative (ZMod 2) := fun e =>
    Multiplicative.ofAdd ((if e = e₁ then 1 else 0) + if e = e₂ then 1 else 0)
  obtain ⟨ψ, hψ⟩ := hc.exists_hom v (by
    rw [← List.prod_toFinset _ hc.nodup]
    simp only [v, ofAdd_add, Finset.prod_mul_distrib]
    rw [← ofAdd_sum, ← ofAdd_sum, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [List.mem_toFinset, hl, h₁, h₂, if_true]
    decide)
  set f := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x x₀)
  have hA : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
  refine ⟨ψ.comp f.toMonoidHom, fun e z he hz => ?_⟩
  change ψ (f z) = v e
  rw [← hψ e ((hl e).2 he)]
  exact (hz.base _).2.hom_eq hA (hend e ((hl e).2 he)).2 ψ

/-- A class of a side meridian or of its inverse is an end class. -/
theorem isEndClass_of_natAbs_eq_one {e : Fin T.edgeCount × Bool} {m : ℤ} (hm : m.natAbs = 1)
    {x : T.cutShell (E : Set (Fin T.edgeCount))}
    {z : FundamentalGroup (T.cutShell (E : Set (Fin T.edgeCount))) x}
    (h : IsLoopClass z (FundamentalGroup.toPath
      (FundamentalGroup.fromPath (T.sideMeridian E e) ^ m))) : T.IsEndClass z e := by
  refine ⟨fun t => meridian_side_mem_cutShell e.2 t, ?_⟩
  obtain rfl | rfl : m = 1 ∨ m = -1 := by omega
  · rwa [zpow_one] at h
  · rw [zpow_neg_one, FundamentalGroup.inv_def] at h
    exact h.of_symm

namespace SliceCircles

variable (C : SliceCircles p E)

/-- Each slice circle is, up to conjugation, a power of the root of its edge. -/
theorem exists_roots
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E)
    (hp : ∀ x, Bijective (FundamentalGroup.map p x)) (x : S.carrier) :
    ∃ D : E → FundamentalGroup S.carrier x, ∀ c s a,
      IsLoopClass a (cls (bandEdge (C.isAnnularBand c) 0)) →
        ∃ (g : FundamentalGroup S.carrier x) (m : ℤ), m.natAbs = (C.exponent c s).natAbs ∧
          a = g * D (C.label c) ^ m * g⁻¹ := by
  have hlayer : ∀ i : Fin T.edgeCount, T.layer i (Ioo 0 1) ⊆ T.shell := fun _ =>
    layer_subset_shell subset_rfl
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_shell hmodel.1)
  let f : FundamentalGroup S.carrier x ≃* FundamentalGroup T.shell (p x) :=
    MulEquiv.ofBijective _ (hp x)
  choose z hz using fun e : Fin T.edgeCount × Bool => exists_isLoopClass (p x)
    ((T.sideMeridian E e).map (setInclusion (B := T.shell) sdiff_subset))
  refine ⟨fun i => f.symm (z (i.1, true)), fun c s a ha => ?_⟩
  set i := (C.label c).1
  have h1 : IsLoopClass (f a) (FundamentalGroup.toPath (FundamentalGroup.fromPath
      ((T.sideMeridian E (i, s)).map (setInclusion (B := T.shell) sdiff_subset)) ^
        C.exponent c s)) :=
    (C.exists_exponent c s).choose_spec.2 x a (ha.bandEdge_height _ _)
  obtain ⟨g₁, h2⟩ := ((hz (i, s)).zpow (C.exponent c s)).exists_conj h1
  obtain ⟨g₂, h3⟩ := ((isEndClass_of_isLoopClass (hz (i, true))).isLoopClass_middle
    (hlayer _)).exists_conj ((isEndClass_of_isLoopClass (hz (i, s))).isLoopClass_middle (hlayer _))
  obtain ⟨δ, hδ, h3⟩ : ∃ δ : ℤ, δ.natAbs = 1 ∧ z (i, s) = g₂ * z (i, true) ^ δ * g₂⁻¹ :=
    h3.elim (fun h => ⟨1, rfl, by rwa [zpow_one]⟩) fun h => ⟨-1, rfl, by rwa [zpow_neg_one]⟩
  obtain ⟨ε, hε, h2⟩ : ∃ ε : ℤ, ε.natAbs = 1 ∧
      f a = g₁ * z (i, s) ^ (C.exponent c s * ε) * g₁⁻¹ :=
    h2.elim (fun h => ⟨1, rfl, by rwa [mul_one]⟩)
      fun h => ⟨-1, rfl, by rwa [mul_neg_one, zpow_neg]⟩
  refine ⟨f.symm (g₁ * g₂), δ * (C.exponent c s * ε),
    by simp [Int.natAbs_mul, hδ, hε], f.injective ?_⟩
  rw [map_mul, map_mul, map_inv, map_zpow, f.apply_symm_apply, f.apply_symm_apply, h2, h3,
    conj_zpow, zpow_mul]
  group
  rfl

end SliceCircles

end GraphThickening

end Canon
