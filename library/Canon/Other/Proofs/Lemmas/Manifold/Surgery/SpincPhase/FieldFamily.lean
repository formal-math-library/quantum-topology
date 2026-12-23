import Canon.Other.Proofs.Lemmas.Analysis.PlaneTransport
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.Coordinates
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# A homotopy of fields off a point read in space

A homotopy of fields off the point added to space is read in space as a continuous family off the
link. The transverse field of a charge at its start extends to a family independent of all its
members off the link and the circles of zeros.

## Main definitions

* `Canon.punctureField`

## Main results

* `Canon.Link.IsSurgeryGluing.continuousOn_pullVector_punctureField`
* `Canon.Link.IsChargeField.exists_field_family`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {p : M}

open Classical in
/-- A family of fields off a point, zero at the point and constant outside the unit interval. -/
def punctureField (H : unitInterval → ∀ x : ({p}ᶜ : Set M), TangentSpace (𝓡 3) (x : M))
    (s : ℝ) (q : M) :
    TangentSpace (𝓡 3) q :=
  if h : q = p then 0 else H (projIcc 0 1 zero_le_one s) ⟨q, h⟩

variable {H : unitInterval → ∀ x : ({p}ᶜ : Set M), TangentSpace (𝓡 3) (x : M)}

omit [IsManifold (𝓡 3) ∞ M] in
lemma punctureField_apply (s : ℝ) {q : M} (h : q ≠ p) :
    punctureField H s q = H (projIcc 0 1 zero_le_one s) ⟨q, h⟩ := dif_neg h

namespace Link.IsSurgeryGluing

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

lemma apply_ne_of_eq_northPole (g : L.IsSurgeryGluing o τ ψ σ) (hp : p = ψ northPole) {x : E3}
    (hx : x ∉ L.image) : ψ (toSphereThree x) ≠ p := fun e =>
  g.apply_mem_exteriorDomain hx (mem_insert_iff.2 (.inl (e.trans hp)))

/-- A homotopy of fields off the added point is continuous when read in space. -/
theorem continuousOn_pullVector_punctureField (g : L.IsSurgeryGluing o τ ψ σ)
    (hp : p = ψ northPole)
    (hH : Continuous fun z : unitInterval × ({p}ᶜ : Set M) =>
      (⟨z.2, H z.1 z.2⟩ : TangentBundle (𝓡 3) M)) :
    ContinuousOn (fun z : ℝ × E3 => pullVector (ψ ∘ toSphereThree) (punctureField H z.1) z.2)
      (univ ×ˢ L.imageᶜ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hψ : Continuous fun z : ↥((univ : Set ℝ) ×ˢ L.imageᶜ) =>
      ψ (toSphereThree (z : ℝ × E3).2) := continuous_iff_continuousAt.2 fun z =>
    (g.isLocalDiffeomorphAt_exterior z.2.2).contMDiffAt.continuousAt.comp
      (f := fun w : ↥((univ : Set ℝ) ×ˢ L.imageᶜ) => (w : ℝ × E3).2)
      (continuous_snd.comp continuous_subtype_val).continuousAt
  have hf := hH.comp (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (hψ.subtype_mk fun z => g.apply_ne_of_eq_northPole hp z.2.2))
  refine (g.continuous_differential_exteriorCoord hf fun z =>
    g.apply_mem_exteriorDomain z.2.2).congr fun z => ?_
  show _ = pullVector (ψ ∘ toSphereThree) (punctureField H (z : ℝ × E3).1) (z : ℝ × E3).2
  rw [g.pullVector_eq_differential _ z.2.2,
    punctureField_apply _ (g.apply_ne_of_eq_northPole hp z.2.2)]
  rfl

/-- Nonvanishing fields are read as nonvanishing vectors. -/
lemma pullVector_punctureField_ne_zero (g : L.IsSurgeryGluing o τ ψ σ) (hp : p = ψ northPole)
    (h0 : ∀ s x, H s x ≠ 0) (s : ℝ) {x : E3} (hx : x ∉ L.image) :
    pullVector (ψ ∘ toSphereThree) (punctureField H s) x ≠ 0 := fun e => by
  have h := differential_pullVector (s := punctureField H s) (g.isLocalDiffeomorphAt_exterior hx)
  rw [e, map_zero] at h
  refine h0 _ _ ((punctureField_apply s (g.apply_ne_of_eq_northPole hp hx)).symm.trans ?_)
  exact h.symm

/-- The start of a homotopy is read as the start. -/
lemma pullVector_punctureField_of_apply (g : L.IsSurgeryGluing o τ ψ σ) (hp : p = ψ northPole)
    {v : ∀ q : M, TangentSpace (𝓡 3) q} {s : unitInterval} (h : ∀ x : ({p}ᶜ : Set M), H s x = v x)
    {x : E3}
    (hx : x ∉ L.image) :
    pullVector (ψ ∘ toSphereThree) (punctureField H (s : ℝ)) x =
      pullVector (ψ ∘ toSphereThree) v x := by
  refine pullVector_eq_of_differential (g.isLocalDiffeomorphAt_exterior hx) ?_
  rw [differential_pullVector (g.isLocalDiffeomorphAt_exterior hx)]
  exact (((punctureField_apply _ (g.apply_ne_of_eq_northPole hp hx)).trans
    ((congrArg (fun t => H t ⟨_, g.apply_ne_of_eq_northPole hp hx⟩) (projIcc_val _ s)).trans
      (h ⟨_, g.apply_ne_of_eq_northPole hp hx⟩))).symm :)

end Link.IsSurgeryGluing

/-- The transverse field of a charge extends, off the link and its zeros, to a family independent
of the members of a homotopy that starts at the field of the charge. -/
theorem Link.IsChargeField.exists_field_family {L C : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} {v : NonsingularVectorField 3 M}
    {w : ∀ x : M, TangentSpace (𝓡 3) x} (g : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C) (hp : p = ψ northPole)
    (hH : Continuous fun z : unitInterval × ({p}ᶜ : Set M) =>
      (⟨z.2, H z.1 z.2⟩ : TangentBundle (𝓡 3) M))
    (h0 : ∀ s x, H s x ≠ 0) (hv : ∀ x : ({p}ᶜ : Set M), H 0 x = v x) :
    ∃ B : ℝ × E3 → E3, ContinuousOn B (univ ×ˢ (L.image ∪ C.image)ᶜ) ∧
      ∀ y ∉ L.image ∪ C.image, B (0, y) = pullVector (ψ ∘ toSphereThree) w y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
          ![pullVector (ψ ∘ toSphereThree) (punctureField H s) y, B (s, y)] := by
  classical
  set S : Set E3 := (L.image ∪ C.image)ᶜ
  have hS : ∀ {y}, y ∈ S → y ∉ L.image ∧ y ∉ C.image := fun hy =>
    ⟨fun h => hy (.inl h), fun h => hy (.inr h)⟩
  let a : C(unitInterval × ↥S, E3) :=
    ⟨fun z => pullVector (ψ ∘ toSphereThree) (punctureField H (z.1 : ℝ)) z.2,
      (g.continuousOn_pullVector_punctureField hp hH).comp_continuous
        (f := fun z : unitInterval × ↥S => ((z.1 : ℝ), (z.2 : E3))) (by fun_prop)
        fun z => ⟨mem_univ _, (hS z.2.2).1⟩⟩
  let b : C(↥S, E3) := ⟨fun y => pullVector (ψ ∘ toSphereThree) w y,
    continuous_iff_continuousAt.2 fun y =>
      (continuousAt_pullVector (g.isLocalDiffeomorphAt_exterior (hS y.2).1) hc.1).comp
        continuousAt_subtype_val⟩
  obtain ⟨B, hB, hB0⟩ := exists_independent_family a
    (fun z => g.pullVector_punctureField_ne_zero hp h0 _ (hS z.2.2).1) b fun y => by
      show LinearIndependent ℝ ![pullVector _ (punctureField H ((0 : unitInterval) : ℝ)) _, _]
      rw [g.pullVector_punctureField_of_apply (v := v.toFun) hp hv (hS y.2).1]
      exact hc.linearIndependent_pullVector g (hS y.2).1 (hS y.2).2
  refine ⟨fun z => if h : z.2 ∈ S then B (projIcc 0 1 zero_le_one z.1, ⟨z.2, h⟩) else 0, ?_,
    fun y hy => ⟨?_, fun s hs => ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (B.continuous.comp (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk
          fun z : ↥((univ : Set ℝ) ×ˢ S) => z.2.2))).congr fun z => ?_
    simp [Set.domRestrict, dif_pos z.2.2]
  · simp only [dif_pos (show y ∈ S from hy), projIcc_left]
    exact hB0 ⟨y, hy⟩
  · simp only [dif_pos (show y ∈ S from hy), projIcc_of_mem _ hs]
    exact hB (⟨s, hs⟩, ⟨y, hy⟩)

end Canon

end
