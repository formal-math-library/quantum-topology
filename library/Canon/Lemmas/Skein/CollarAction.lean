/-
The action of the skein algebra of a boundary surface along an end collar: values, uniqueness
and the dependence on the collar.
-/
import Canon.Skein.CollarAction
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.CollarPush

/-!
# The collar action: values and uniqueness

For an end collar `e : F × ℝ → M` (`h : Skein.IsCollarOfEnd oF o e`) the homomorphism of
algebras `Skein.collarAction h R A` has the values `[L₁] · [L₂] = [outer e (L₁) ∪ shrink e (L₂)]`
on the classes of framed links, and it is the only bilinear map with these values.

## Main results

* `Skein.IsCollarOfEnd.isOpenEmbedding`, `Skein.IsCollarOfEnd.exists_height_bound`: an end collar
  is an open embedding and runs out of every compact set.
* `Skein.IsCollarOfEnd.collarAction_mk_mk`: the values on the classes of framed links.
* `Skein.IsCollarOfEnd.collarAction_mk_mk_of_disjoint`: the values on framed links of `M` off the
  collar, `[L₁] · [L₂] = [e (L₁) ∪ L₂]`.
* `Skein.IsCollarOfEnd.eq_collarAction`: uniqueness.
* `Skein.IsCollarOfEnd.collarAction_mk_empty`: the action on the empty link of `M` is the
  homomorphism induced by the collar.
* `Skein.isCollarOfEnd_id`, `Skein.collarAction_id`: the thickened surface is a collar of its own
  upper end, and acts on itself by left multiplication.
* `Skein.IsCollarOfEnd.comp_prodMap`, `Skein.IsCollarOfEnd.collarAction_comp_prodMap`: the change
  of the action under a change of the parametrisation of the boundary.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M}

namespace IsCollarOfEnd

/-- An end collar is an open embedding. -/
theorem isOpenEmbedding (h : IsCollarOfEnd oF o e) : Topology.IsOpenEmbedding e :=
  h.1.isLocalHomeomorph.isOpenEmbedding_of_injective h.2.1

/-- An end collar runs out of every compact set: the heights of the collar points in a compact
subset of `M` are bounded above. -/
theorem exists_height_bound (h : IsCollarOfEnd oF o e) {K : Set M} (hK : IsCompact K) :
    ∃ T : ℝ, ∀ p, e p ∈ K → p.2 < T :=
  Collar.exists_height_bound h.1.isOpenMap h.2.1 h.2.2.2 hK

variable (R : Type*) [CommRing R] (A : Rˣ) [T2Space F] [T2Space M]

/-- **The values of the collar action.**  For an end collar `e`, the action sends the classes of
a framed link `L₁` of `F × ℝ` and a framed link `L₂` of `M` to the class of any framed link of
`M` whose underlying set is the union of the outer copy of `L₁` with the shrunk copy of `L₂`. -/
theorem collarAction_mk_mk (h : IsCollarOfEnd oF o e)
    {L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {L₂ L : FramedLink I' M}
    (hL : (L : Set M) = Collar.outer e '' (L₁ : Set (F × ℝ)) ∪ Collar.shrink e '' (L₂ : Set M)) :
    collarAction h R A (SkeinModule.mk (thickenedOrientation oF) R A L₁)
      (SkeinModule.mk o R A L₂) = SkeinModule.mk o R A L :=
  Classical.choose_spec (Collar.existsUnique_algHom_collar R A h.1 h.2.1 h.2.2.1 h.2.2.2).exists
    L₁ L₂ L hL

/-- **The action on framed links off the collar.**  For an end collar `e`, the action sends
the classes of a framed link `L₁` of `F × ℝ` and a framed link `L₂` of `M` which does not meet
the collar to the class of any framed link of `M` whose underlying set is the union of `L₂`
with the copy `e (L₁)` of `L₁` in the collar. -/
theorem collarAction_mk_mk_of_disjoint (h : IsCollarOfEnd oF o e)
    {L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {L₂ K : FramedLink I' M}
    (hd : Disjoint (range e) (L₂ : Set M))
    (hK : (K : Set M) = e '' (L₁ : Set (F × ℝ)) ∪ (L₂ : Set M)) :
    collarAction h R A (SkeinModule.mk (thickenedOrientation oF) R A L₁)
      (SkeinModule.mk o R A L₂) = SkeinModule.mk o R A K := by
  have hfix : Collar.shrink e '' (L₂ : Set M) = (L₂ : Set M) := by
    have hw : ∀ w ∈ (L₂ : Set M), Collar.shrink e w = w := fun w hw =>
      Collar.push_of_notMem_range (fun hr => Set.disjoint_left.1 hd hr hw) _
    ext w
    constructor
    · rintro ⟨w', hw', rfl⟩
      rw [hw w' hw']
      exact hw'
    · intro hw'
      exact ⟨w, hw', hw w hw'⟩
  obtain ⟨K', hK'⟩ := FramedLink.exists_coe_eq_image_union_image
    (Collar.contMDiff_level h.1.contMDiff Collar.contDiff_lift)
    (Collar.injective_level h.2.1 Collar.deriv_lift_pos)
    (Collar.preserves_level h.1.contMDiff h.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos)
    (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2) (Collar.injective_shrink h.2.1)
    (Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2)
    (Collar.disjoint_range_outer_shrink h.2.1) L₁ L₂
  rw [h.collarAction_mk_mk R A hK']
  rw [hfix] at hK'
  refine Collar.mk_eq_of_level_family R A h.1.contMDiff h.2.1 h.2.2.1 Collar.contDiff_lift
    contDiff_id Collar.deriv_lift_pos (fun t => ?_) (S := univ) (fun _ _ => mem_univ _)
    (C := L₂) ?_ L₁ hK' hK
  · have hid : deriv (id : ℝ → ℝ) t = 1 := by simp
    rw [hid]
    exact one_pos
  · refine hd.mono_left ?_
    rintro _ ⟨p, -, rfl⟩
    exact mem_range_self p

/-- **Uniqueness of the collar action.**  For an end collar, a bilinear map with the values of
the collar action on the classes of framed links is the collar action. -/
theorem eq_collarAction (h : IsCollarOfEnd oF o e)
    {B : SkeinAlgebra oF R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A}
    (hB : ∀ (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ L : FramedLink I' M),
      (L : Set M) = Collar.outer e '' (L₁ : Set (F × ℝ)) ∪ Collar.shrink e '' (L₂ : Set M) →
        B (SkeinModule.mk (thickenedOrientation oF) R A L₁) (SkeinModule.mk o R A L₂) =
          SkeinModule.mk o R A L) : B = (collarAction h R A).toLinearMap :=
  Collar.bilinear_collar_unique R A h.1 h.2.1 h.2.2.1 h.2.2.2 hB
    fun _ _ _ hL => h.collarAction_mk_mk R A hL

/-- **The action on the empty link.**  For an end collar, an element of the skein algebra of
the surface acts on the class of the empty link of `M` by its image under the homomorphism of
skein modules induced by the collar. -/
theorem collarAction_mk_empty (h : IsCollarOfEnd oF o e) (x : SkeinAlgebra oF R A) :
    collarAction h R A x (SkeinModule.mk o R A ∅) =
      SkeinModule.map (thickenedOrientation oF) o R A e x :=
  Collar.bilinear_collar_empty R A h.1.contMDiff h.2.1 h.2.2.1
    (B := (collarAction h R A).toLinearMap) (fun _ _ _ hL => h.collarAction_mk_mk R A hL) x

end IsCollarOfEnd

variable (R : Type*) [CommRing R] (A : Rˣ)

variable (oF)

/-- The thickened surface `F × ℝ` is a collar of its own upper end: the identity is an end
collar. -/
theorem isCollarOfEnd_id : IsCollarOfEnd oF (thickenedOrientation oF) (id : F × ℝ → F × ℝ) :=
  ⟨(Diffeomorph.refl (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) ∞).isLocalDiffeomorph, injective_id,
    Manifold.Orientation.Preserves.id _, by
      rw [image_id]
      exact isClosed_le continuous_const continuous_snd⟩

/-- **The thickened surface acts on itself by left multiplication.**  Along the identity collar
of `F × ℝ`, the collar action is the product of the skein algebra of `F`. -/
theorem collarAction_id [T2Space F] (x y : SkeinAlgebra oF R A) :
    collarAction (isCollarOfEnd_id oF) R A x y = x * y :=
  Collar.bilinear_collar_id R A (B := (collarAction (isCollarOfEnd_id oF) R A).toLinearMap)
    (fun _ _ _ hL => (isCollarOfEnd_id oF).collarAction_mk_mk R A hL) x y

section Reparametrise

variable {oF} {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {F₂ : Type*}
  [TopologicalSpace F₂] [ChartedSpace H₂ F₂] [IsManifold I₂ ∞ F₂]
  {oF₂ : Manifold.Orientation I₂ F₂}

omit R A in
/-- An end collar composed, at each height, with an orientation-preserving diffeomorphism onto
the parametrising surface is an end collar. -/
theorem IsCollarOfEnd.comp_prodMap (h : IsCollarOfEnd oF o e) (Φ : F₂ ≃ₘ^∞⟮I₂, I⟯ F)
    (hΦ : oF₂.Preserves oF Φ) : IsCollarOfEnd oF₂ o (e ∘ Prod.map Φ (id : ℝ → ℝ)) := by
  have hΦ' : ContMDiff (I₂.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map Φ (id : ℝ → ℝ)) :=
    contMDiff_prodMap_id Φ.contMDiff
  have hloc : IsLocalDiffeomorph (I₂.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map Φ (id : ℝ → ℝ)) :=
    IsLocalDiffeomorph.prodMap Φ.isLocalDiffeomorph
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  refine ⟨fun p => IsLocalDiffeomorphAt.comp I' M (hloc p) (h.1 _),
    h.2.1.comp (Φ.injective.prodMap injective_id), fun p => ?_, ?_⟩
  · exact (h.2.2.1 _).comp (preserves_prodMap_id_of_contMDiff Φ.contMDiff hΦ p)
      (h.1.contMDiff.mdifferentiableAt (by simp)) (hΦ'.mdifferentiableAt (by simp))
  · have himage : Prod.map Φ (id : ℝ → ℝ) '' {p | 0 ≤ p.2} = {p | 0 ≤ p.2} := by
      ext ⟨x, t⟩
      constructor
      · rintro ⟨q, hq, hqx⟩
        have h2 : q.2 = t := congrArg Prod.snd hqx
        exact h2 ▸ hq
      · intro hx
        exact ⟨(Φ.symm x, t), hx, Prod.ext (Φ.apply_symm_apply x) rfl⟩
    rw [image_comp, himage]
    exact h.2.2.2

/-- **Change of the parametrisation.**  The action depends on the parametrisation of the
boundary: along an end collar composed with an orientation-preserving diffeomorphism `Φ` of the
parametrising surfaces, an element of the skein algebra acts as its image under the isomorphism
of skein algebras induced by `Φ` acts along the given collar. -/
theorem IsCollarOfEnd.collarAction_comp_prodMap [T2Space F] [T2Space F₂] [T2Space M]
    (h : IsCollarOfEnd oF o e)
    (Φ : F₂ ≃ₘ^∞⟮I₂, I⟯ F) (hΦ : oF₂.Preserves oF Φ) (x : SkeinAlgebra oF₂ R A) :
    collarAction (h.comp_prodMap Φ hΦ) R A x =
      collarAction h R A (SkeinAlgebra.mapAlgEquiv Φ hΦ x) := by
  have key := (h.comp_prodMap Φ hΦ).eq_collarAction R A
    (B := (collarAction h R A).toLinearMap.comp
      (SkeinModule.map (thickenedOrientation oF₂) (thickenedOrientation oF) R A (Prod.map Φ id)))
    fun L₁ L₂ L hL => by
      rw [LinearMap.comp_apply, SkeinModule.map_prodMap_id_mk Φ.contMDiff Φ.injective hΦ]
      refine h.collarAction_mk_mk R A ?_
      rw [hL, FramedLink.coe_map_prodMap_id Φ.contMDiff Φ.injective hΦ, image_image]
      unfold Collar.shrink
      rw [Collar.push_comp_prodMap (f := (Φ : F₂ → F)) h.2.1 Φ.bijective]
      rfl
  exact (LinearMap.congr_fun key x).symm

end Reparametrise

end Skein
