import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Setting
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Published3.Knot.SurgeryDual

/-!
# The inverse of a pair of fillings

In the proof of the cyclic surgery theorem a `Canon.SpherePair.Gluing` is a diffeomorphism of the
complements of two knots, written in tubes on the circle.  If the first tube and the diffeomorphism
preserve orientation, it is an official surgery dual with coefficient `1 / n`, and the inverse
gluing is the official inverse surgery.

## Main results

* `Published3.Links.SpherePairSymm.exists_surgeryDual`
* `Published3.Links.SpherePairSymm.symm_apply`
-/

open Set
open Canon (coreCircle)
open Canon.SpherePair
open scoped Manifold ContDiff

namespace Published3.Links.SpherePairSymm

variable (S : Gluing) {o : Manifold.Orientation (𝓡 3) S.source.carrier}
  {o' : Manifold.Orientation (𝓡 3) S.target.carrier} {K : Knot.Link (𝓡 3) S.source.carrier 1}
  {T : Knot.Tube K} {K' : Knot.Link (𝓡 3) S.target.carrier 1} {T' : Knot.Tube K'}

/-- The complement of the knot of a tube is the complement of the core of its parametrisation on the
circle. -/
theorem coe_complement {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [T2Space M] [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
    {f : Circle × ℂ → M} (hT : ∀ t w, T 0 (t, w) = f (Circle.exp t, w)) :
    (K.complement : Set M) = (coreCircle f)ᶜ := by
  refine congrArg compl ?_
  ext x
  constructor
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [Subsingleton.elim i 0, ← T.core, hT]
    exact mem_range_self _
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    dsimp only
    rw [← hT, T.core]
    exact mem_iUnion.2 ⟨0, mem_range_self t⟩

/-- A gluing whose tube and map preserve orientation is an official surgery dual, with the same
tubes and the same map. -/
theorem exists_surgeryDual (hT : ∀ t w, T 0 (t, w) = S.tube (Circle.exp t, w))
    (hT' : ∀ t w, T' 0 (t, w) = S.dualTube (Circle.exp t, w)) (ho : T.PreservesOrientation o)
    (hS : ∀ x ∉ coreCircle S.tube, o.PreservesAt o' S.map x) :
    ∃ D : SurgeryDual o o' S.framing T T',
      ∀ x, (D.toDiffeomorph x : S.target.carrier) = S.map x := by
  have hK (x) : x ∈ K.complement ↔ x ∉ coreCircle S.tube := by
    rw [← SetLike.mem_coe, coe_complement hT, mem_compl_iff]
  have hloc (x) (hx : x ∈ K.complement) := S.isLocalDiffeomorphAt_map x ((hK x).1 hx)
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (U := K'.complement) hloc
    (coe_complement hT ▸ S.injOn_map)
    (by rw [coe_complement hT, coe_complement hT', S.image_map])
  refine ⟨⟨Φ, Manifold.Orientation.preserves_restrictOpens_of_comp hΦ
    (fun v => Φ.mdifferentiable (by simp) v)
    (fun x hx => (hloc x hx).mdifferentiableAt (by simp)) fun x hx => hS x ((hK x).1 hx), ho,
    fun x t u θ hx => ?_⟩, hΦ⟩
  have hexp : Complex.exp (u + θ * Complex.I) = (Real.exp u : ℂ) * Circle.exp θ := by
    rw [Complex.exp_add, Complex.ofReal_exp, Circle.coe_exp]
  rw [hΦ, hx, hT, hT', hexp, S.map_tube_exp _ _ (Real.exp_pos u)]
  refine congrArg (fun z => S.dualTube (z, _)) ?_
  rw [Circle.exp_add, zpow_neg, ← Circle.exp_zsmul, zsmul_eq_mul, mul_inv_cancel_right]

/-- **The inverse surgery.**  If the official surgery dual `D` has the map of the gluing `S`, then
the inverse of `D` has the map of the inverse of `S`. -/
theorem symm_apply (D : SurgeryDual o o' S.framing T T')
    (hT : ∀ t w, T 0 (t, w) = S.tube (Circle.exp t, w))
    (hD : ∀ x, (D.toDiffeomorph x : S.target.carrier) = S.map x) (y : K'.complement) :
    (D.symm.toDiffeomorph y : S.source.carrier) = S.symm.map y.1 := by
  obtain ⟨x, rfl⟩ := D.toDiffeomorph.surjective y
  have hx : (x : S.source.carrier) ∉ coreCircle S.tube := (coe_complement hT).subset x.2
  exact (congrArg Subtype.val (D.toDiffeomorph.symm_apply_apply x)).trans
    ((congrArg S.invMap (hD x)).trans (S.invMap_map hx)).symm

end Published3.Links.SpherePairSymm
