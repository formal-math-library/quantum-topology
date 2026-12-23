/-
The linking numbers of a banded link of the 3-sphere, from a surgery presentation.
-/
import Canon.Lemmas.WRT.SphereTrace.Exterior
import Canon.Lemmas.Kirby.SurgeryMeridianLinking

/-!
# The linking numbers of a banded link from a surgery presentation

Let `T` be a tube of a link `L` with `n + k` components in the 3-sphere, let surgery along the first
`n` solid tori give the 3-sphere again, and let the other ones be carried to the tube `TK` of a
link `K`.  Then some integral vector `a`, equal to `1` on the components that are carried over, is
sent by the linking matrix of `L` to `0` on the surgered components, and on the others to the sums
of the rows of the linking matrix of `K`: the values on the meridians of the class that is `1` on
all meridians of `K`.

## Main results

* `WRT.SphereTrace.exists_linkingVector`: this vector.
-/

open scoped Manifold ContDiff
open Metric FundamentalGroup

noncomputable section

namespace WRT.SphereTrace

variable {n k : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k)}
  {T : Knot.Tube L}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {TK : Knot.Tube K}

/-- The map of the surgery carries the last solid tori over when both tubes are conjugated on the
same components. -/
theorem apply_conjOn (hcarry : ∀ (j : Fin k) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1,
      g (T (Fin.natAdd n j) (s, w)) = TK j (s, w)) (c : Fin (n + k) → Bool) (j : Fin k) {p : ℝ × ℂ}
    (hp : ‖p.2‖ ≤ 1) :
    g (T.conjOn c (Fin.natAdd n j) p) = TK.conjOn (fun j => c (Fin.natAdd n j)) j p :=
  hcarry j _ _ (mem_closedBall_zero_iff.2 ((Knot.Tube.norm_discConjIf_snd _ p).trans_le hp))

/-- If the tube `T`, conjugated on some components, preserves orientation, then so does the tube
to which surgery carries its last solid tori, conjugated on the same components. -/
theorem preserves_conjOn
    (hsur : IsSurgeryAlong (T.sublink (Fin.castAddEmb k)) (Manifold.sphereOrientation 3) g)
    (hcarry : ∀ (j : Fin k) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1,
      g (T (Fin.natAdd n j) (s, w)) = TK j (s, w)) {c : Fin (n + k) → Bool}
    (hc : (T.conjOn c).PreservesOrientation (Manifold.sphereOrientation 3)) :
    (TK.conjOn fun j => c (Fin.natAdd n j)).PreservesOrientation
      (Manifold.sphereOrientation 3) := by
  intro j
  refine (Knot.Tube.preserves_or_preserves_neg _ j _ _).resolve_right fun h => ?_
  obtain ⟨-, -, hg, hp⟩ := hsur
  let T' := T.conjOn c
  have hx : T' (Fin.natAdd n j) 0 ∉ (T.sublink (Fin.castAddEmb k)).closedTube :=
    apply_natAdd_notMem_closedTube j _
  have hcl : IsClosed (T.sublink (Fin.castAddEmb k)).closedTube := Knot.Tube.isClosed_closedTube _
  have hgx : MDifferentiableAt (𝓡 3) (𝓡 3) g (T' (Fin.natAdd n j) 0) :=
    (hg.contMDiffAt (hcl.isOpen_compl.mem_nhds hx)).mdifferentiableAt (by simp)
  have h1 := Manifold.Orientation.PreservesAt.comp (hp _ hx) (hc (Fin.natAdd n j) 0) hgx
    (((T'.contMDiff_self (Fin.natAdd n j)).mdifferentiable (by simp)) _)
  refine (h1.congr_of_eventuallyEq ?_).not_neg (h 0)
  filter_upwards [(isOpen_ball (x := (0 : ℝ × ℂ)) (ε := 1)).mem_nhds (by simp)] with p hp'
  refine apply_conjOn hcarry c j ?_
  rw [mem_ball_zero_iff] at hp'
  exact (norm_snd_le p).trans hp'.le

/-- **The linking numbers of a banded link from a surgery presentation.**  If surgery on the first
components of a framed link gives the 3-sphere again, its linking matrix sends some vector, equal
to `1` on the other components, to `0` on the surgered ones and to the sums of the rows of the
linking matrix of the new link on the other ones. -/
theorem exists_linkingVector
    (hsur : IsSurgeryAlong (T.sublink (Fin.castAddEmb k)) (Manifold.sphereOrientation 3) g)
    (hcarry : ∀ (j : Fin k) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1,
      g (T (Fin.natAdd n j) (s, w)) = TK j (s, w)) :
    ∃ a : Fin (n + k) → ℤ, (∀ j : Fin k, a (Fin.natAdd n j) = 1) ∧
      (∀ i : Fin n, ∑ b, L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1)
        (Fin.castAdd k i) b * a b = 0) ∧
      ∀ j : Fin k, ∑ b, L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1)
        (Fin.natAdd n j) b * a b =
          ∑ b, K.linkingMatrix (fun i => (TK.corePair i).sphereLinkingNumber 0 1) j b := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hLc : PathConnectedSpace L.complement := isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube T)
  have hKc : PathConnectedSpace K.complement := isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube TK)
  obtain ⟨F, hF, hnull⟩ := exists_exteriorMap hsur hcarry
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  have hc' := preserves_conjOn hsur hcarry hc
  let T' := T.conjOn c
  let TK' := TK.conjOn fun j => c (Fin.natAdd n j)
  let y₀ : L.complement := Classical.choice hLc.nonempty
  let P : ∀ i, Path (T'.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  let Q : ∀ j, Path (TK'.basePoint j) (F y₀) := fun j => PathConnectedSpace.somePath _ _
  obtain ⟨ξK, hKm, hKp⟩ := TK'.exists_monoidHom_linkingMatrix hc' Q fun _ => (1 : ℤ)
  let ζ : FundamentalGroup L.complement y₀ →* Multiplicative ℤ :=
    ξK.comp (FundamentalGroup.map F y₀)
  -- the classes of the curves on the boundary tori that are carried over
  have hcar : ∀ (j : Fin k) (p q : ℤ), ζ (fundamentalGroupMulEquivOfPath (P (Fin.natAdd n j))
      (fromPath (Path.Homotopic.Quotient.mk (T'.torusLoop (Fin.natAdd n j) p q)))) =
        ξK (fundamentalGroupMulEquivOfPath (Q j)
          (fromPath (Path.Homotopic.Quotient.mk (TK'.torusLoop j p q)))) := fun j p q => by
    obtain ⟨ℓ, hℓ⟩ := exists_circleMap (T'.torusLoop (Fin.natAdd n j) p q)
    have h1 := ((representsLoop_mulEquivOfPath_iff (P (Fin.natAdd n j))).2
      (representsLoop_fromPath _ ℓ hℓ)).map F
    refine h1.map_eq ξK ((representsLoop_mulEquivOfPath_iff (Q j)).2
      (representsLoop_fromPath _ (F.comp ℓ) fun s => Subtype.ext ?_))
    have hn : ‖Complex.exp (p * (2 * Real.pi * (s : ℝ)) * Complex.I)‖ = 1 := by
      rw [← Complex.norm_exp_ofReal_mul_I (p * (2 * Real.pi * (s : ℝ)))]
      push_cast
      rfl
    rw [ContinuousMap.comp_apply, hℓ s, hF, T'.coe_torusLoop, TK'.coe_torusLoop]
    · exact apply_conjOn hcarry c j hn.le
    · rw [T'.coe_torusLoop, ← T.openTube_conjOn c, T'.apply_mem_openTube_iff]
      exact hn.not_lt
  let a : Fin (n + k) → ℤ := fun i => Multiplicative.toAdd (ζ (fundamentalGroupMulEquivOfPath (P i)
    (fromPath (Path.Homotopic.Quotient.mk (T'.torusLoop i 1 0)))))
  obtain ⟨ξ, hξm, hξp⟩ := T'.exists_monoidHom_linkingMatrix hc P a
  have heq : ζ = ξ := by
    refine MonoidHom.ext fun y => div_eq_one.1 ?_
    refine (MonoidHom.div_apply ζ ξ y).symm.trans
      (T'.eq_one_of_forall_torusLoop (ζ / ξ) P (fun i => ?_) y)
    rw [MonoidHom.div_apply, div_eq_one, hξm]
    rfl
  have hfr : (fun i => (T'.corePair i).sphereLinkingNumber 0 1) =
      fun i => (T.corePair i).sphereLinkingNumber 0 1 := funext fun i => by rw [T.corePair_conjOn]
  have hfr' : (fun i => (TK'.corePair i).sphereLinkingNumber 0 1) =
      fun i => (TK.corePair i).sphereLinkingNumber 0 1 := funext fun i => by rw [TK.corePair_conjOn]
  refine ⟨a, fun j => ?_, fun i => ?_, fun j => ?_⟩
  · exact congrArg Multiplicative.toAdd ((hcar j 1 0).trans (hKm j))
  · obtain ⟨μ, hμ⟩ := exists_circleMap (T'.torusLoop (Fin.castAdd k i) 0 1)
    have h1 := (representsLoop_mulEquivOfPath_iff (P (Fin.castAdd k i))).2
      (representsLoop_fromPath _ μ hμ)
    have h2 := killsLoop_of_nullhomotopic ξK (hnull i μ fun z => by
      obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * (t : ℝ))))
      rw [← T.conjOn_apply_one c, hμ t, hm, T'.periodic_int, T'.coe_torusLoop]
      simp)
    have h3 := (hξp (Fin.castAdd k i)).symm.trans
      ((DFunLike.congr_fun heq _).symm.trans (h2 _ (h1.map F)))
    rw [hfr] at h3
    simpa only [toAdd_ofAdd, toAdd_one, smul_eq_mul] using congrArg Multiplicative.toAdd h3
  · have h3 := (hξp (Fin.natAdd n j)).symm.trans
      ((DFunLike.congr_fun heq _).symm.trans ((hcar j 0 1).trans (hKp j)))
    rw [hfr, hfr'] at h3
    simpa only [toAdd_ofAdd, smul_eq_mul, mul_one] using congrArg Multiplicative.toAdd h3

end WRT.SphereTrace
