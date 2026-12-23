/-
The compression property on the fibres over joined points.
-/
import Canon.Lemmas.Topology.VerticalPath

/-!
# Compression on the fibres of a path connected base

Let `c : X → F` be a map of two Serre fibrations over `B`.  If the map of the fibres over one point
has the compression property for `(Iⁿ, ∂Iⁿ)`, then so does the map of the fibres over every point
that is joined to it.

## Main results

* `FibrewiseMap.isCompressingAt_of_comp`: the compression property may be tested on a space that
  retracts to the source.
* `FibrewiseMap.isCompressingAt_fibreMap_of_joined`: the fibres over joined points.
-/

open DeltaGeneratedQuillen Topology unitInterval

noncomputable section

namespace FibrewiseMap

variable {X F B : Type*} [TopologicalSpace X] [TopologicalSpace F] [TopologicalSpace B]
  {c : C(X, F)} {q : C(F, B)} {n : ℕ}

/-- The compression property may be tested on a space that retracts to the source. -/
theorem isCompressingAt_of_comp {Z : Type*} [TopologicalSpace Z] (i : C(Z, X)) (r : C(X, Z))
    (h : ∀ x, i (r x) = x) (hc : IsCompressingAt (c.comp i) n) : IsCompressingAt c n :=
  fun f H hH => by
    obtain ⟨L, hL, hLH⟩ := hc (r.comp f) H fun b => (hH b).trans (congrArg c (h (f b)).symm)
    exact ⟨i.comp L, fun b => (congrArg i (hL b)).trans (h _), hLH⟩

/-- **The compression property on the fibres** does not depend on the point of the base. -/
theorem isCompressingAt_fibreMap_of_joined (hX : IsSerreFibration (q.comp c))
    (hF : IsSerreFibration q) {b b₀ : B} (hb : Joined b b₀)
    (h : IsCompressingAt (fibreMap c q b₀) n) : IsCompressingAt (fibreMap c q b) n := by
  have hp := isSerreFibration_verticalEnd hX hF
  -- the fillers are moved along a lift of a path
  have hfill : ∀ y, q y = b → ∀ f : C(Cube.boundary (Fin n), VerticalPath c q),
      (∀ s, verticalEnd c q (f s) = y) → ∃ L : C(I^(Fin n), VerticalPath c q),
        (∀ s : Cube.boundary (Fin n), L s = f s) ∧ ∀ z, verticalEnd c q (L z) = y := by
    rintro y rfl f hf
    obtain ⟨γ⟩ := hb
    obtain ⟨G, hG0, hG⟩ := hF 0 (.const _ y) (γ.toContinuousMap.comp .snd) fun _ => γ.source
    have hG1 : q (G (default, 1)) = b₀ := (DFunLike.congr_fun hG (default, 1)).trans γ.target
    obtain ⟨L, hL, hpL⟩ := exists_lift_of_filler hp (exists_filler_verticalEnd (hG1.symm ▸ h))
      (G.comp ⟨fun z : (I^(Fin n)) × I => (default, z.2), by fun_prop⟩) (fun _ => rfl) f
      fun s => (hG0 default).trans (hf s).symm
    exact ⟨L, hL, fun z => (hpL z).trans (hG0 default)⟩
  intro f H hH
  have hfc := continuous_subtype_val.comp f.continuous
  obtain ⟨L, hL, hpL⟩ := exists_lift_of_filler hp (hfill (H fun _ => 0).1 (H fun _ => 0).2)
    ((⟨fun z => (H z).1, continuous_subtype_val.comp H.continuous⟩ : C(I^(Fin n), F)).comp
      (cubeContract n)) (fun z => congrArg (fun z => (H z).1) (cubeContract_one z))
    ⟨fun s => ⟨((f s).1, .const I (c (f s).1)), rfl, fun _ => rfl⟩,
      (hfc.prodMk (ContinuousMap.continuous_const'.comp (c.continuous.comp hfc))).subtype_mk _⟩
    fun s => (congrArg (fun z => (H z).1) (cubeContract_zero s.1)).trans
      (congrArg Subtype.val (hH s))
  have hpL' : ∀ z, (L z).1.2 1 = (H z).1 := fun z =>
    (hpL z).trans (congrArg (fun z => (H z).1) (cubeContract_zero z))
  have hLc : Continuous fun z => (L z).1 := continuous_subtype_val.comp L.continuous
  have hLb : ∀ z, q (c (L z).1.1) = b := fun z => by
    rw [← (L z).2.2 1, hpL', (H z).2]
  refine ⟨⟨fun z => ⟨(L z).1.1, hLb z⟩, (continuous_fst.comp hLc).subtype_mk _⟩,
    fun s => Subtype.ext (congrArg (fun z : VerticalPath c q => z.1.1) (hL s)), ⟨{
      toFun := fun z => ⟨(L z.2).1.2 z.1, ((L z.2).2.2 _).trans (hLb z.2)⟩
      continuous_toFun := ((continuous_snd.comp (hLc.comp continuous_snd)).eval
        continuous_fst).subtype_mk _
      map_zero_left := fun z => Subtype.ext (L z).2.1
      map_one_left := fun z => Subtype.ext (hpL' z)
      prop' := fun t z hz => Subtype.ext (by
        change (L z).1.2 t = c (L z).1.1
        rw [hL ⟨z, hz⟩]
        rfl) }⟩⟩

end FibrewiseMap
