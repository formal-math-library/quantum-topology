/-
The corners of a second smooth triangulation are counterclockwise on the Farey set of the first.
-/
import Canon.Lemmas.QuantumTrace.Orientation.LiftOrder
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.FareySet.Circular

/-!
# Smooth triangulations and the cyclic order of the Farey set

Let `T` be the lift of a smooth ideal triangulation `lam` of an oriented surface `S` to its
universal cover `p : X → S`, with Farey set `C`, and let a second ideal triangulation `lam'` of
`S`, smooth for the same orientation, be lifted to a second universal cover `p' : X' → S` with
Farey set `C'`.  Let `Ψ : X ≃ₜ X'` be a homeomorphism over `S` and `φ : C ≃ C'` the bijection of
the cusps that it induces.  Then `φ⁻¹` sends the three cusps of every corner of the second
lifted triangulation to three cusps in counterclockwise order; so `φ` is an isomorphism of
cyclic orders (`FareySet.IdealTriangulation.IsLabelling.sbtw_equiv_iff_of_forall_isCorner`).

The disc drawing of `X` that comes with `T` reads the lifted faces of both triangulations, and
`Surface.IdealTriangulation.IsSmooth.sbtw_of_lift` compares them.

## Main results

* `FareySet.IdealTriangulation.exists_lift_sbtw`: through every point of the cover over a face
  of `lam` there is a lift of that face whose vertices are drawn counterclockwise.
* `FareySet.IdealTriangulation.sbtw_symm_of_isCorner_of_isSmooth`: the corners of the second
  triangulation are counterclockwise on the Farey set of the first.
-/

open scoped Manifold Topology ContDiff
open Filter Surface

namespace FareySet

namespace IdealTriangulation

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {G : Type*} [Group G]
  [MulAction G X] [SimplyConnectedSpace X] {C : Type*} [CircularOrder C] [MulAction G C]
  {p : X → S} {cusp : C → Filter X} {ι : Type*}

/-- **Lifts of the faces through every point, drawn counterclockwise.**  Let `T` be a lifted
triangulation whose faces are lifts of the faces of `lam`, and let `d`, `θ` be a disc drawing of
the cover with the angles of the cusps.  Then through every point `y` of the cover over a point
of a face of `lam` there is a lift of that face, read continuously by `d`, which runs at the
vertices `0`, `1`, `2` into points of the unit circle whose angles are in counterclockwise
order. -/
theorem exists_lift_sbtw (T : FareySet.IdealTriangulation G p cusp ι) {n : ℕ}
    {lam : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G T.label lam.side π) (hL : HasFaceLifts p cusp T.label lam π)
    {d : X → ℂ} {θ : C → Real.Angle} (hd : Continuous d)
    (hdθ : ∀ c : C, Tendsto d (cusp c) (𝓝 ((θ c).toCircle : ℂ)))
    (hθ : ∀ a b c : C, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c))
    (f : Fin n) (x : idealTriangle) (y : X) (hy : p y = lam.faceMap f x) :
    ∃ (L : idealTriangle → X) (θ₀ : Fin 3 → Real.Angle), Continuous (fun z => d (L z)) ∧
      (∀ z, p (L z) = lam.faceMap f z) ∧ L x = y ∧ sbtw (θ₀ 0) (θ₀ 1) (θ₀ 2) ∧
      ∀ j, Tendsto (fun z => d (L z)) (vertexFilter j) (𝓝 ((θ₀ j).toCircle : ℂ)) := by
  obtain ⟨v, a, b, hcor, hπc⟩ := hπ.surj (f, 0)
  obtain ⟨L₀, hL₀c, hL₀p, hL₀v, hL₀a, hL₀b⟩ := hL v a b hcor
  rw [hπc] at hL₀p hL₀v hL₀a hL₀b
  have hq := T.isQuotientCoveringMap
  -- a translate of the lift passes through the point
  obtain ⟨g, hg⟩ : ∃ g : G, g • L₀ x = y :=
    hq.apply_eq_iff_mem_orbit.1 (hy.trans (hL₀p x).symm)
  have hsmul : ∀ c : C, Tendsto (fun e : X => g • e) (cusp c) (cusp (g • c)) := fun c => by
    rw [← T.map_smul_cusp g c]
    exact tendsto_map
  have hcont : Continuous fun e : X => g • e := hq.continuous_const_smul g
  refine ⟨fun z => g • L₀ z, ![θ (g • v), θ (g • a), θ (g • b)],
    hd.comp (hcont.comp hL₀c), fun z => ?_, hg, ?_, fun j => ?_⟩
  · rw [← hL₀p z]
    exact hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  · show sbtw (θ (g • v)) (θ (g • a)) (θ (g • b))
    rw [← hθ, sbtw_iff_not_btw]
    intro hb
    have h1 := T.btw_smul g⁻¹ _ _ _ hb
    rw [inv_smul_smul, inv_smul_smul, inv_smul_smul] at h1
    exact (sbtw_iff_not_btw.1 hcor.1) h1
  · fin_cases j
    · exact (hdθ (g • v)).comp ((hsmul v).comp hL₀v)
    · exact (hdθ (g • a)).comp ((hsmul a).comp hL₀a)
    · exact (hdθ (g • b)).comp ((hsmul b).comp hL₀b)

/-- **The corners of a second smooth triangulation are counterclockwise.**  Let `T` be a lifted
triangulation on the universal cover `p : X → S` whose faces are lifts of the faces of an ideal
triangulation `lam` of `S`, and let `label'` be a labelling of the pairs of cusps of a second
cover `p' : X' → S` whose faces are lifts of the faces of `lam'`.  Let `lam` and `lam'` be
smooth for the same orientation of `S`, and let `Ψ : X ≃ₜ X'` be a homeomorphism over `S` that
carries the neighbourhoods of the cusp `c` to those of the cusp `φ c`, for a bijection `φ` of
the cusps.  Then `φ⁻¹` sends the cusps of every corner of `label'` to three cusps in
counterclockwise order. -/
theorem sbtw_symm_of_isCorner_of_isSmooth [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {X' : Type*} [TopologicalSpace X'] {C' : Type*} [CircularOrder C']
    {p' : X' → S} {cusp' : C' → Filter X'} {ι' : Type*}
    (T : FareySet.IdealTriangulation G p cusp ι) {n n' : ℕ}
    {lam : Surface.IdealTriangulation S (Fin n) ι}
    {lam' : Surface.IdealTriangulation S (Fin n') ι'} {o : Manifold.Orientation (𝓡∂ 2) S}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (hlam' : lam'.IsSmooth (𝓡∂ 2) o)
    {π : C × C × C → Fin n × Fin 3} (hπ : IsCornerMap G T.label lam.side π)
    (hL : HasFaceLifts p cusp T.label lam π) {label' : Sym2 C' → Option ι'}
    {π' : C' × C' × C' → Fin n' × Fin 3} (hL' : HasFaceLifts p' cusp' label' lam' π')
    (Ψ : X ≃ₜ X') (φ : C ≃ C') (hΨ : ∀ z, p' (Ψ z) = p z)
    (hφ : ∀ c : C, map Ψ (cusp c) = cusp' (φ c)) {v x y : C'} (h : IsCorner label' v x y) :
    sbtw (φ.symm v) (φ.symm x) (φ.symm y) := by
  obtain ⟨d, θ, hd, hdi, hd1, hdθ, hθ⟩ := T.exists_disc
  obtain ⟨L', hL'c, hL'p, hL'v, hL'x, hL'y⟩ := hL' v x y h
  -- the lifted face, carried to the first cover
  have hback : ∀ c : C', Tendsto Ψ.symm (cusp' c) (cusp (φ.symm c)) := by
    intro c
    have h1 := hφ (φ.symm c)
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1, tendsto_map'_iff]
    have e : (Ψ.symm ∘ Ψ : X → X) = id := funext fun z => Ψ.symm_apply_apply z
    rw [e]
    exact tendsto_id
  generalize (π' (v, x, y)).2 = k at hL'v hL'x hL'y
  generalize (π' (v, x, y)).1 = f' at hL'p
  have hvert : ∀ i : Fin 3, Tendsto (fun z => Ψ.symm (L' z)) (vertexFilter (k + i))
      (cusp (![φ.symm v, φ.symm x, φ.symm y] i)) := by
    intro i
    fin_cases i
    · have e : k + (0 : Fin 3) = k := add_zero k
      show Tendsto (fun z => Ψ.symm (L' z)) (vertexFilter (k + 0)) (cusp (φ.symm v))
      rw [e]
      exact (hback v).comp hL'v
    · exact (hback x).comp hL'x
    · exact (hback y).comp hL'y
  -- the three cusps are distinct, hence so are their angles
  have hvx : φ.symm v ≠ φ.symm x := fun e => h.ne_fst_snd (φ.symm.injective e)
  have hxy : φ.symm x ≠ φ.symm y := fun e => h.ne_snd_thd (φ.symm.injective e)
  have hvy : φ.symm v ≠ φ.symm y := fun e => h.ne_fst_thd (φ.symm.injective e)
  have hne : θ (φ.symm v) ≠ θ (φ.symm x) ∧ θ (φ.symm x) ≠ θ (φ.symm y) ∧
      θ (φ.symm v) ≠ θ (φ.symm y) := by
    rcases sbtw_or_sbtw hvx hvy hxy with h1 | h1
    · have h2 := (hθ _ _ _).1 h1
      exact ⟨fun e => sbtw_irrefl_left (e ▸ h2), fun e => sbtw_irrefl_right (e ▸ h2),
        fun e => sbtw_irrefl_left_right (e ▸ h2)⟩
    · have h2 := (hθ _ _ _).1 h1
      exact ⟨fun e => sbtw_irrefl_left_right (e ▸ h2), fun e => sbtw_irrefl_right (e.symm ▸ h2),
        fun e => sbtw_irrefl_left (e ▸ h2)⟩
  -- the angles at the vertices `0`, `1`, `2` of the face
  set θ' : Fin 3 → Real.Angle := fun j => θ (![φ.symm v, φ.symm x, φ.symm y] (j - k)) with hθ'
  have hθ'k : ∀ i : Fin 3, θ' (k + i) = θ (![φ.symm v, φ.symm x, φ.symm y] i) := fun i => by
    show θ (![φ.symm v, φ.symm x, φ.symm y] (k + i - k)) = _
    rw [add_sub_cancel_left]
  have hθ'ne : ∀ j j' : Fin 3, j ≠ j' → θ' j ≠ θ' j' := by
    have key : ∀ i i' : Fin 3, i ≠ i' → θ (![φ.symm v, φ.symm x, φ.symm y] i) ≠
        θ (![φ.symm v, φ.symm x, φ.symm y] i') := by
      intro i i' hii'
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hii'
      · exact hne.1
      · exact hne.2.2
      · exact hne.1.symm
      · exact absurd rfl hii'
      · exact hne.2.1
      · exact hne.2.2.symm
      · exact hne.2.1.symm
      · exact absurd rfl hii'
    intro j j' hjj'
    exact key (j - k) (j' - k) fun e => hjj' (sub_left_injective e)
  have hlim : ∀ j, Tendsto (fun z => d (Ψ.symm (L' z))) (vertexFilter j)
      (𝓝 ((θ' j).toCircle : ℂ)) := by
    intro j
    have e : k + (j - k) = j := add_sub_cancel k j
    have h1 := (hdθ _).comp (hvert (j - k))
    rw [e] at h1
    exact h1
  have hmain : sbtw (θ' 0) (θ' 1) (θ' 2) := by
    refine hlam.sbtw_of_lift hlam' hdi hd1
      (fun f x₀ y₀ hy₀ => T.exists_lift_sbtw hπ hL hd hdθ hθ f x₀ y₀ hy₀) (f' := f')
      (L' := fun z => Ψ.symm (L' z)) (hd.comp (Ψ.symm.continuous.comp hL'c)) (fun z => ?_)
      (hθ'ne 0 1 (by decide)) (hθ'ne 1 2 (by decide)) (hθ'ne 0 2 (by decide)) hlim
    rw [← hΨ, Homeomorph.apply_symm_apply]
    exact hL'p z
  -- back to the vertices `k`, `k + 1`, `k + 2`
  have hrot : sbtw (θ' (k + 0)) (θ' (k + 1)) (θ' (k + 2)) := by
    fin_cases k
    · exact hmain
    · exact hmain.cyclic_left
    · exact hmain.cyclic_right
  rw [hθ'k 0, hθ'k 1, hθ'k 2] at hrot
  exact (hθ _ _ _).2 hrot

end IdealTriangulation

end FareySet
