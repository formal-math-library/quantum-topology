/-
The topology of families of curves outside the hole of a magnetic term.
-/
import Canon.Geometry.SkeinCount.CurveSpace
import Canon.Lemmas.BareCurves.Linear.ThreefoldFrames
import Canon.Lemmas.SkeinCount.Magnetic.Curve

/-!
# Families of curves outside the hole

## Main result

* `SkeinsOnBranes.MagneticTerm.hasCurveTopology_lift`: curves which miss the hole have the same
  topology as curves in the space.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace SkeinsOnBranes.MagneticTerm

variable {T : MagneticTerm}

/-- The tangent vectors of the space are tangent vectors of `ℂ³`. -/
theorem isInducing_tangentMap_val : IsInducing
    (tangentMap 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) (Subtype.val : T.space → Fin 3 → ℂ)) :=
  BareCurves.isInducing_tangentMap IsInducing.subtypeVal
    (contMDiff_subtype_val (n := 1)) fun x => by
    rw [Manifold.mfderiv_opens_subtype_val]
    exact Function.injective_id

/-- **Curves which miss the hole have the same topology as curves in the space.** -/
theorem hasCurveTopology_lift {Ω : Type*} [TopologicalSpace Ω]
    {curve : Ω → NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} (h : ∀ c p, (curve c).toFun p ∈ T.space)
    (hc : HasCurveTopology curve) : HasCurveTopology fun c => T.lift (curve c) (h c) := by
  refine ⟨hc.1, fun c₀ U hU hn k K O hK => ?_⟩
  choose O' hO' hO using fun i => isInducing_tangentMap_val.isOpen_iff.1 (hK i).2.1
  have hval (c : Ω) (p : (curve c).carrier) :
      (curve c).toFun p ∈ Subtype.val '' U ↔ (T.lift (curve c) (h c)).toFun p ∈ U :=
    ⟨fun ⟨x, hx, hp⟩ => (Subtype.ext hp : x = (T.lift (curve c) (h c)).toFun p) ▸ hx,
      fun hp => ⟨_, hp, rfl⟩⟩
  have htan (c : Ω) (ψ : (curve c₀).carrier → (curve c).carrier) (v : TangentBundle (𝓡∂ 2)
      (curve c₀).carrier) (hψ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ v.proj) :
      tangentMap 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) Subtype.val
        (tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ((T.lift (curve c) (h c)).toFun ∘ ψ) v) =
      tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ((curve c).toFun ∘ ψ) v :=
    (tangentMap_comp_at v ((contMDiff_subtype_val (n := 1)).mdifferentiableAt (by simp))
      (((T.lift (curve c) (h c)).contMDiff_toFun.mdifferentiableAt (by simp)).comp _ hψ)).symm
  have hK' (i : Fin k) : tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (curve c₀).toFun '' K i ⊆ O' i := by
    rintro _ ⟨v, hv, rfl⟩
    exact (congrArg (· ∈ O' i) (htan c₀ id v mdifferentiableAt_id)).mp
      ((hO i).superset ((hK i).2.2 ⟨v, hv, rfl⟩))
  filter_upwards [hc.2 c₀ (Subtype.val '' U) (T.space.isOpen.isOpenMap_subtype_val _ hU)
    (fun p q hpq => (hval c₀ p).2 (hn p q hpq)) k K O' fun i => ⟨(hK i).1, hO' i, hK' i⟩]
    with c ⟨V, ψ, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨V, ψ, h1, fun p hp => h2 fun hp' => hp ((hval c₀ p).1 hp'), h3, h4, h5,
    fun i v hv hvV => (hO i).subset ((congrArg (· ∈ O' i) (htan c ψ v
      ((h3.contMDiffAt (h1.mem_nhds hvV)).mdifferentiableAt (by simp)))).mpr (h6 i v hv hvV)), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (hval c p).1 (h7 ⟨p, hp, rfl⟩)

end SkeinsOnBranes.MagneticTerm
