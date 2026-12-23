/-
States that agree on a common body of two gluings.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Normalise
import Canon.Lemmas.NormalSurfaces.Pattern.Birth

/-!
# States that agree on a common body of two gluings

Two gluings share some of their tetrahedra.  When a state of the first has all its crossings in
the shared tetrahedra and across shared faces, and a state of the second has the same points and
regions there, the crossings of the first are crossings of the second with the same flips.  If the
group of the second retracts onto that of the first and carries one system of translations into
the other up to a change of place of each tetrahedron, the first state develops when the second
does.

## Main results

* `NormalSurfaces.FlagMove.Develops.pullback`: developing passes back along a retraction of
  groups to an invariant part of the flags.
* `LowDimensionalTopology.Tower.exists_crossingEmbedding`: the crossings of the body.
* `LowDimensionalTopology.Tower.develops_of_body`: the state develops.
* `LowDimensionalTopology.Tower.not_isSpherical_of_bodies`: it is no union of spheres when the other state
  is none and two copies of the body fill the other gluing.
-/

open Equiv

namespace NormalSurfaces.FlagMove

variable {Φ Ψ G G' : Type*} [Group G] [Group G']

/-- **Developing passes back along a retraction of groups**, to a part of the flags that the
involutions keep, after a change of place that they keep. -/
theorem Develops.pullback (e : Φ → Ψ) (he : Function.Injective e) {r₀ r₁ r₂ : Perm Φ}
    {s₀ s₁ s₂ : Perm Ψ} {shift : Φ → G} {shift' : Ψ → G'}
    (h₀ : ∀ φ, e (r₀ φ) = s₀ (e φ)) (h₁ : ∀ φ, e (r₁ φ) = s₁ (e φ))
    (h₂ : ∀ φ, e (r₂ φ) = s₂ (e φ)) (j : G →* G') (r : G' →* G) (hrj : ∀ k, r (j k) = k)
    (u : Φ → G') (hu₀ : ∀ φ, u (r₀ φ) = u φ) (hu₁ : ∀ φ, u (r₁ φ) = u φ)
    (hs : ∀ φ, shift' (e φ) = u φ * j (shift φ) * (u (r₂ φ))⁻¹)
    (hD : Develops s₀ s₁ s₂ shift') : Develops r₀ r₁ r₂ shift := by
  classical
  intro H _ F hF₁ hF₂
  have hout : ∀ {p : Perm Φ} {q : Perm Ψ}, (∀ φ, e (p φ) = q (e φ)) → ∀ ψ,
      (∀ φ, e φ ≠ ψ) → ∀ φ, e φ ≠ q ψ := fun {p q} hpq ψ hψ φ hφ => by
    refine hψ (p⁻¹ φ) (q.injective ?_)
    rw [← hpq, Perm.coe_inv, Equiv.apply_symm_apply, hφ]
  let F' : Ψ → G' → H := fun ψ k =>
    if h : ∃ φ, e φ = ψ then F h.choose (r (k * u h.choose)) else 1
  have hin : ∀ φ k, F' (e φ) k = F φ (r (k * u φ)) := fun φ k => by
    simp only [F', dif_pos (show ∃ φ', e φ' = e φ from ⟨φ, rfl⟩)]
    rw [he (Exists.choose_spec (p := fun φ' => e φ' = e φ) ⟨φ, rfl⟩)]
  have hnot : ∀ ψ, (∀ φ, e φ ≠ ψ) → ∀ k, F' ψ k = 1 := fun ψ hψ k =>
    dif_neg fun ⟨φ, hφ⟩ => hψ φ hφ
  obtain ⟨P, hP₁, hP₂, hP⟩ := hD H F' (fun ψ k => by
    by_cases hψ : ∃ φ, e φ = ψ
    · obtain ⟨φ, rfl⟩ := hψ
      rw [← h₁, hin, hin, hF₁, hu₁]
    · have hψ' : ∀ φ, e φ ≠ ψ := fun φ hφ => hψ ⟨φ, hφ⟩
      rw [hnot _ (hout h₁ ψ hψ'), hnot _ hψ']) fun ψ k => by
    by_cases hψ : ∃ φ, e φ = ψ
    · obtain ⟨φ, rfl⟩ := hψ
      have hk : r (k * shift' (e φ) * u (r₂ φ)) = r (k * u φ) * shift φ := by
        rw [hs, mul_assoc, inv_mul_cancel_right, ← mul_assoc, map_mul, hrj]
      rw [← h₂, ← h₀, ← h₀, hin, hin, hin, hin, hu₀, hu₀, hk]
      exact hF₂ φ _
    · have hψ' : ∀ φ, e φ ≠ ψ := fun φ hφ => hψ ⟨φ, hφ⟩
      rw [hnot _ (hout h₂ ψ hψ'), hnot _ (hout h₀ _ (hout h₂ ψ hψ')), hnot _ hψ',
        hnot _ (hout h₀ ψ hψ')]
  refine ⟨fun φ k => P (e φ) (j k * (u φ)⁻¹), fun φ k => ?_, fun φ k => ?_, fun φ k => ?_⟩
  · show P (e (r₁ φ)) (j k * (u (r₁ φ))⁻¹) = _
    rw [h₁, hu₁, hP₁]
  · show P (e (r₂ φ)) (j (k * shift φ) * (u (r₂ φ))⁻¹) = P (e φ) (j k * (u φ)⁻¹)
    rw [h₂, ← hP₂ (e φ) (j k * (u φ)⁻¹), hs, map_mul]
    group
  · show (P (e φ) (j k * (u φ)⁻¹))⁻¹ * P (e (r₀ φ)) (j k * (u (r₀ φ))⁻¹) = _
    rw [h₀, hu₀, hP, ← h₀, hin, hin, hu₀, inv_mul_cancel_right, hrj]

end NormalSurfaces.FlagMove

namespace LowDimensionalTopology.Tower

open NormalSurfaces

variable {σ τ τ' : Type} {g : TetrahedralGluing τ} {g' : TetrahedralGluing τ'} {N : ℕ}
  {Q : State g N} {Q' : State g' N} {body : σ → τ} {ι : σ → τ'}
  (hbody : Function.Injective body) (hι : Function.Injective ι)
  (hpts : ∀ s, Q'.pts (ι s) = Q.pts (body s))
  (hrel : ∀ s a p q, Q'.rel (ι s, a) p q ↔ Q.rel (body s, a) p q)
  (hall : ∀ φ : Q.Crossing, ∃ s, body s = φ.tetrahedron)
  (hglue : ∀ (φ : Q.Crossing) s, body s = φ.tetrahedron → ∃ s',
    (g.partner (φ.tetrahedron, φ.face)).1 = body s' ∧
      g'.partner (ι s, φ.face) = (ι s', (g.partner (φ.tetrahedron, φ.face)).2) ∧
      g'.vertexMap (ι s, φ.face) = g.vertexMap (φ.tetrahedron, φ.face))

include hbody hι hpts hrel hall hglue in
/-- The crossings of a state with all crossings in the body are crossings of the other state, with
the same flips, in the same shared tetrahedra. -/
theorem exists_crossingEmbedding :
    ∃ (e : Q.Crossing → Q'.Crossing) (s : Q.Crossing → σ), Function.Injective e ∧
      (∀ φ, body (s φ) = φ.tetrahedron ∧ (e φ).tetrahedron = ι (s φ) ∧ (e φ).face = φ.face ∧
        (e φ).near = φ.near ∧ (e φ).far = φ.far) ∧
      (∀ φ, e (Q.endPerm φ) = Q'.endPerm (e φ)) ∧ (∀ φ, e (Q.sidePerm φ) = Q'.sidePerm (e φ)) ∧
      ∀ φ, e (Q.sheetPerm φ) = Q'.sheetPerm (e φ) := by
  choose s hs using hall
  have hs' : ∀ {φ : Q.Crossing} {t : σ}, body t = φ.tetrahedron → s φ = t := fun h =>
    hbody ((hs _).trans h.symm)
  let e : Q.Crossing → Q'.Crossing := fun φ =>
    { tetrahedron := ι (s φ)
      face := φ.face
      near := φ.near
      far := φ.far
      onFace_near := φ.onFace_near
      onFace_far := φ.onFace_far
      adj := φ.adj
      near_mem := by rw [hpts, hs]; exact φ.near_mem
      far_notMem := by rw [hpts, hs]; exact φ.far_notMem }
  refine ⟨e, s, fun φ ψ h => ?_, fun φ => ⟨hs φ, rfl, rfl, rfl, rfl⟩, fun φ => ?_, fun φ => ?_,
    fun φ => ?_⟩
  · have ht : s φ = s ψ := hι (congrArg (fun χ : Q'.Crossing => χ.tetrahedron) h)
    exact State.Crossing.ext (by rw [← hs φ, ← hs ψ, ht])
      (congrArg (fun χ : Q'.Crossing => χ.face) h) (congrArg (fun χ : Q'.Crossing => χ.near) h)
      (congrArg (fun χ : Q'.Crossing => χ.far) h)
  · obtain ⟨hne, ht, ha, hr, hd⟩ := φ.isOtherEnd_endFlip
    have htt : s φ.endFlip = s φ := hs' ((hs φ).trans ht.symm)
    refine ((State.Crossing.IsOtherEnd.endFlip_eq (φ := e φ) (ψ := e φ.endFlip)
      ⟨fun h => hne ?_, congrArg ι htt, ha, ?_, ?_⟩)).symm
    · exact State.Crossing.ext ht ha (congrArg (fun χ : Q'.Crossing => χ.near) h)
        (congrArg (fun χ : Q'.Crossing => χ.far) h)
    · show Q'.rel (ι (s φ), φ.face) φ.near φ.endFlip.near
      rw [hrel, hs]
      exact hr
    · show Q'.dualRel (ι (s φ), φ.face) φ.far φ.endFlip.far
      unfold State.dualRel at hd ⊢
      simp only [hpts, hrel, hs]
      exact hd
  · exact State.Crossing.eq_sideFlip (φ := e φ) (ψ := e φ.sideFlip)
      (congrArg ι (hs' (hs φ))) rfl rfl φ.sideFlip_face_ne
  · obtain ⟨s', h1, h2, h3⟩ := hglue φ (s φ) (hs φ)
    refine State.Crossing.ext ?_ ?_ ?_ ?_
    · show ι (s φ.sheetFlip) = (g'.partner (ι (s φ), φ.face)).1
      rw [h2, hs' (φ := φ.sheetFlip) h1.symm]
    · show (g.partner (φ.tetrahedron, φ.face)).2 = (g'.partner (ι (s φ), φ.face)).2
      rw [h2]
    · show φ.near.map (g.vertexMap (φ.tetrahedron, φ.face)) =
        φ.near.map (g'.vertexMap (ι (s φ), φ.face))
      rw [h3]
    · show φ.far.map (g.vertexMap (φ.tetrahedron, φ.face)) =
        φ.far.map (g'.vertexMap (ι (s φ), φ.face))
      rw [h3]

include hbody hι hpts hrel hall hglue in
/-- **A state with all crossings in the body develops** when the other state does and a retraction
of groups takes the translations of the second gluing back to those of the first on the crossed
faces, up to a change of place of each shared tetrahedron. -/
theorem develops_of_body {G G' : Type} [Group G] [Group G'] {κ : τ × Fin 4 → G}
    {κ' : τ' × Fin 4 → G'} (j : G →* G') (r : G' →* G) (hrj : ∀ k, r (j k) = k) (u : σ → G')
    (hκ : ∀ (φ : Q.Crossing) s s', body s = φ.tetrahedron →
      body s' = (g.partner (φ.tetrahedron, φ.face)).1 →
        κ' (ι s, φ.face) = u s * j (κ (φ.tetrahedron, φ.face)) * (u s')⁻¹)
    (hD : Q'.Develops κ') : Q.Develops κ := by
  obtain ⟨e, s, he, hspec, h₀, h₁, h₂⟩ :=
    exists_crossingEmbedding hbody hι hpts hrel hall hglue
  have hsame : ∀ {φ ψ : Q.Crossing}, ψ.tetrahedron = φ.tetrahedron → s ψ = s φ := fun h =>
    hbody (by rw [(hspec _).1, (hspec _).1, h])
  refine FlagMove.Develops.pullback e he h₀ h₁ h₂ j r hrj (fun φ => u (s φ)) (fun φ => ?_)
    (fun φ => ?_) (fun φ => ?_) hD
  · exact congrArg u (hsame φ.isOtherEnd_endFlip.2.1)
  · exact congrArg u (hsame rfl)
  · show κ' ((e φ).tetrahedron, (e φ).face) = _
    rw [(hspec φ).2.1, (hspec φ).2.2.1]
    exact hκ φ _ _ (hspec φ).1 ((hspec _).1)

omit hbody hι in
/-- **A state is no union of spheres** when two copies of its body fill a gluing with a state on
the same points and regions that is none. -/
theorem not_isSpherical_of_bodies [Finite τ'] (hbody : Function.Injective body)
    (ι₂ : Bool → σ → τ') (hι₂ : Function.Bijective fun p : Bool × σ => ι₂ p.1 p.2)
    (hpts : ∀ k s, Q'.pts (ι₂ k s) = Q.pts (body s))
    (hrel : ∀ k s a p q, Q'.rel (ι₂ k s, a) p q ↔ Q.rel (body s, a) p q)
    (hall : ∀ φ : Q.Crossing, ∃ s, body s = φ.tetrahedron)
    (hglue : ∀ (k : Bool) (φ : Q.Crossing) s, body s = φ.tetrahedron → ∃ s',
      (g.partner (φ.tetrahedron, φ.face)).1 = body s' ∧
        g'.partner (ι₂ k s, φ.face) = (ι₂ k s', (g.partner (φ.tetrahedron, φ.face)).2) ∧
        g'.vertexMap (ι₂ k s, φ.face) = g.vertexMap (φ.tetrahedron, φ.face))
    (h : ¬ Q'.IsSpherical) : ¬ Q.IsSpherical := by
  have hinj : ∀ k, Function.Injective (ι₂ k) := fun k s t e =>
    congrArg Prod.snd (@hι₂.1 (k, s) (k, t) e)
  choose e s he hspec h₀ h₁ h₂ using fun k =>
    exists_crossingEmbedding hbody (hinj k) (hpts k) (hrel k) hall (hglue k)
  have hcov : ∀ ψ : Q'.Crossing, ∃ k φ, e k φ = ψ := fun ψ => by
    obtain ⟨⟨k, t⟩, ht⟩ := hι₂.2 ψ.tetrahedron
    dsimp only at ht
    let φ : Q.Crossing :=
      { tetrahedron := body t
        face := ψ.face
        near := ψ.near
        far := ψ.far
        onFace_near := ψ.onFace_near
        onFace_far := ψ.onFace_far
        adj := ψ.adj
        near_mem := by rw [← hpts k, ht]; exact ψ.near_mem
        far_notMem := by rw [← hpts k, ht]; exact ψ.far_notMem }
    obtain ⟨hs, h3, h4, h5, h6⟩ := hspec k φ
    exact ⟨k, φ, State.Crossing.ext (by rw [h3, hbody hs, ht]) h4 h5 h6⟩
  let K : Set Q'.Crossing := Set.range (e false)
  have hcompl : Set.range (e true) = Kᶜ := by
    refine Set.Subset.antisymm ?_ fun ψ hψ => ?_
    · rintro _ ⟨φ, rfl⟩ ⟨χ, hχ⟩
      have h3 := congrArg (fun ψ : Q'.Crossing => ψ.tetrahedron) hχ
      simp only [(hspec false χ).2.1, (hspec true φ).2.1] at h3
      simpa using congrArg Prod.fst (@hι₂.1 (false, _) (true, _) h3)
    · obtain ⟨k, φ, rfl⟩ := hcov ψ
      cases k with
      | false => exact absurd ⟨φ, rfl⟩ hψ
      | true => exact ⟨φ, rfl⟩
  have hclosed : ∀ {p : Perm Q.Crossing} {q : Perm Q'.Crossing}, (∀ x, q (q x) = x) →
      (∀ φ, e false (p φ) = q (e false φ)) → ∀ ψ, q ψ ∈ K ↔ ψ ∈ K := fun {p q} hq hpq ψ =>
    ⟨fun ⟨φ, hφ⟩ => ⟨p φ, by rw [hpq, hφ, hq]⟩, fun ⟨φ, hφ⟩ => ⟨p φ, by rw [hpq, hφ]⟩⟩
  have hQ' := Q'.isFlagSurface
  have hadd := FlagMove.defect_eq_add (K := K) (hclosed hQ'.invol₀ (h₀ false))
    (hclosed hQ'.invol₁ (h₁ false)) (hclosed hQ'.invol₂ (h₂ false))
  have hk : ∀ {p : Perm Q.Crossing} {q : Perm Q'.Crossing} (hq : ∀ x, q x ∈ K ↔ x ∈ K),
      (∀ φ, e false (p φ) = q (e false φ)) → ∀ φ,
        Equiv.ofInjective _ (he false) (p φ) = q.subtypePerm hq (Equiv.ofInjective _ (he false) φ) :=
    fun _ hpq φ => Subtype.ext (hpq φ)
  have hk' : ∀ {p : Perm Q.Crossing} {q : Perm Q'.Crossing} (hq : ∀ x, q x ∈ Kᶜ ↔ x ∈ Kᶜ),
      (∀ φ, e true (p φ) = q (e true φ)) → ∀ φ,
        (Equiv.ofInjective _ (he true)).trans (Equiv.setCongr hcompl) (p φ) = q.subtypePerm hq
          ((Equiv.ofInjective _ (he true)).trans (Equiv.setCongr hcompl) φ) :=
    fun _ hpq φ => Subtype.ext (hpq φ)
  rw [← FlagMove.defect_congr _ (hk _ (h₀ false)) (hk _ (h₁ false)) (hk _ (h₂ false)),
    ← FlagMove.defect_congr _ (hk' _ (h₀ true)) (hk' _ (h₁ true)) (hk' _ (h₂ true))] at hadd
  intro hQ
  refine h ?_
  unfold FlagMove.defect at hadd
  unfold State.IsSpherical State.chi State.numComponents at hQ ⊢
  unfold State.componentSetoid at hQ ⊢
  omega

end LowDimensionalTopology.Tower
