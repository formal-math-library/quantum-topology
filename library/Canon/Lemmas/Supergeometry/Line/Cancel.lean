import Canon.Lemmas.Supergeometry.Line.Rigidity
import Canon.Supergeometry.EuclideanLine.Bordism

/-!
# Cancelling isometries

An isometry of families of super Euclidean lines over the identity of the parameters can be
cancelled on the left.

## Main results

* `Supermanifold.LineFamily.Isometry.agreeAt_of_comp_eq`
* `Supermanifold.LineBordism.Map.ext_onFamily`: a map of bordisms is determined by the map of the
  families.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

theorem apply_injective {A : SuperCommAlgebra} (g : LineIsometry A) :
    Function.Injective g.apply :=
  Function.LeftInverse.injective (g := g⁻¹.apply) fun m => by
    rw [← LineIsometry.apply_mul, inv_mul_cancel, LineIsometry.apply_one]

variable {S T : Supermanifold.{0}} {Z Y : LineFamily S}

/-- Morphisms that become equal after an isometry agree near each point where they are equal. -/
theorem LineFamily.Isometry.agreeAt_of_comp_eq (φ : Isometry (.id S) Z Y) {l l' : Hom T Z.total}
    (h : φ.map.comp l = φ.map.comp l') {t : T.space} (ht : l t = l' t) : l.AgreeAt l' t := by
  have hp : Z.proj.comp l = Z.proj.comp l' := by
    have key (k : Hom T Z.total) : Z.proj.comp k = Y.proj.comp (φ.map.comp k) :=
      (congrArg (Hom.comp · k) φ.proj_comp).symm.trans (Hom.comp_assoc _ _ _)
    rw [key, key, h]
  obtain ⟨c', hc', hy'⟩ := Z.exists_chart (l t)
  obtain ⟨c, hc, hy⟩ := Y.exists_chart (φ.map (l t))
  obtain ⟨V, g, W, h₁, h₂, hV, hyW, e⟩ := φ.isometricAt c' hc' c hc (l t) hy' hy
  let U : Opens T.space := Opens.comap l.toContinuousMap W ⊓ Opens.comap l'.toContinuousMap W
  have hU : U ≤ Opens.comap l.toContinuousMap W := inf_le_left
  have hU' : U ≤ Opens.comap l'.toContinuousMap W := inf_le_right
  have key (k : Hom T Z.total) (hk : U ≤ Opens.comap k.toContinuousMap W) :
      c.coords.map ((φ.map.comp k).pullTo fun x hx => h₂ (hk hx)) =
        (g.map ((Z.proj.comp k).pullTo fun x hx => hV (hk hx))).apply
          (c'.coords.map (k.pullTo fun x hx => h₁ (hk hx))) := by
    have e' := congrArg (LinePoint.map (k.pullTo hk)) e
    rw [LineIsometry.map_apply, LineIsometry.map_map] at e'
    refine (congrArg (LinePoint.map · c.coords) (φ.map.pullTo_comp_pullTo k h₂ hk)).symm.trans
      (e'.trans (congrArg₂ (fun r r' => LineIsometry.apply (LineIsometry.map r g)
        (LinePoint.map r' c'.coords)) (Z.proj.pullTo_comp_pullTo k hV hk)
          (k.pullTo_comp_restrict hk h₁)))
  have e' : c'.coords.map (l.pullTo fun x hx => h₁ (hU hx)) =
      c'.coords.map (l'.pullTo fun x hx => h₁ (hU' hx)) :=
    apply_injective _ ((key l hU).symm.trans ((congrArg (LinePoint.map · c.coords)
      (Hom.pullTo_congr h _ _)).trans ((key l' hU').trans
        (congrArg (fun r => LineIsometry.apply (LineIsometry.map r g) _)
          (Hom.pullTo_congr hp.symm _ _)))))
  refine ⟨U, ⟨hyW, show l' t ∈ W from ht ▸ hyW⟩, (Z.isOpenEmbedding c' hc').hom_ext
    (fun x => h₁ (hU x.2)) (fun x => h₁ (hU' x.2)) ?_ ?_⟩
  · rw [← Hom.comp_assoc, hp, Hom.comp_assoc]
  · have hT : (⊤ : Opens (T.sub U).space) ≤ Opens.comap (T.incl U).toContinuousMap U :=
      fun t _ => t.2
    have key' (k : Hom T Z.total) (hk : U ≤ Opens.comap k.toContinuousMap c'.domain) :
        (c'.coords.map (k.pullTo hk)).map ((T.incl U).pullTo hT) =
          c'.coords.map ((k.comp (T.incl U)).pullTo fun t ht => hk (hT ht)) :=
      congrArg (LinePoint.map · c'.coords) (k.pullTo_comp_pullTo (T.incl U) hk hT)
    exact (key' l _).symm.trans ((congrArg (LinePoint.map ((T.incl U).pullTo hT)) e').trans
      (key' l' _))

/-- Maps of objects that agree near the core after an isometry that is injective on the positive
side agree near the core. -/
theorem LineObject.agreeNear_of_comp {S' : Supermanifold.{0}} {Y' : LineObject S'}
    {Y : LineObject S} {Z : LineFamily S} {σ : LocalHom Y.total Z.total}
    (hσ : LineFamily.IsIsometry (.id S) Y.toLineFamily Z σ)
    (hi : InjOn σ.map (Subtype.val ⁻¹' (Y.plus : Set Y.total.space)))
    {κ κ' : LocalHom Y'.total Y.total} (h : κ.image Y'.plus ⊆ Y.plus)
    (h' : κ'.image Y'.plus ⊆ Y.plus)
    (e : (σ.comp κ).AgreeNear (range Y'.incl) (σ.comp κ')) :
    κ.AgreeNear (range Y'.incl) κ' := by
  obtain ⟨U, hU, hU', hY, e⟩ := e
  have hκ : U ≤ κ.domain := fun x hx => (LocalHom.mem_domain_comp.1 (hU hx)).1
  have hκ' : U ≤ κ'.domain := fun x hx => (LocalHom.mem_domain_comp.1 (hU' hx)).1
  have hk : ∀ x, κ.map.comp (Y'.total.inclusion hκ) x ∈ σ.domain := fun x =>
    (LocalHom.mem_domain_comp.1 (hU x.2)).2
  have hk' : ∀ x, κ'.map.comp (Y'.total.inclusion hκ') x ∈ σ.domain := fun x =>
    (LocalHom.mem_domain_comp.1 (hU' x.2)).2
  let l := (κ.map.comp (Y'.total.inclusion hκ)).lift hk
  let l' := (κ'.map.comp (Y'.total.inclusion hκ')).lift hk'
  have e' : σ.map.comp l = σ.map.comp l' := (σ.comp_map_comp_inclusion κ hU hκ hk).symm.trans
    (e.trans (σ.comp_map_comp_inclusion κ' hU' hκ' hk'))
  have hplus (x : U) (hx : x.1 ∈ Y'.plus) : l x = l' x :=
    hi (h ⟨⟨x.1, hκ x.2⟩, hx, rfl⟩) (h' ⟨⟨x.1, hκ' x.2⟩, hx, rfl⟩)
      (congrArg (fun k : Hom (Y'.total.sub U) Z.total => k x) e')
  have hcore (x : U) (hx : x.1 ∈ range Y'.incl) : l x = l' x := by
    have hc : IsClosed {x : U | l x = l' x} :=
      isClosed_eq l.toContinuousMap.continuous l'.toContinuousMap.continuous
    refine hc.closure_subset_iff.2 (fun x hx => hplus x hx)
      (U.2.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_subset_closure_preimage
        (Y'.core_subset_closure hx).1)
  have key (k : Hom (Y'.total.sub U) (Y.total.sub σ.domain)) :
      (hσ.restrict (le_refl σ.domain)).map.comp k = σ.map.comp k :=
    (Hom.comp_assoc _ _ _).trans (congrArg σ.map.comp
      (incl_comp_injective (congrArg (Hom.comp · k) (incl_comp_inclusion le_rfl))))
  refine LocalHom.agreeNear_of_agreeAt hκ hκ' hY fun x hx => ?_
  obtain ⟨V, hV, e⟩ := (hσ.restrict le_rfl).agreeAt_of_comp_eq
    ((key l).trans (e'.trans (key l').symm)) (hcore x hx)
  refine ⟨V, hV, ?_⟩
  rw [← incl_comp_lift _ hk, ← incl_comp_lift _ hk']
  exact congrArg (Y.total.incl σ.domain).comp e

namespace LineBordism

variable {S' : Supermanifold.{0}} {f : Hom S' S} {Y' Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S}

/-- A map to the incoming object of a bordism is determined by its composite with the map of this
object to the bordism. -/
theorem eq_of_incoming_comp (B : LineBordism Y₀ Y₁) {χ χ' : LineObject.Map f Y' Y₀}
    (h : B.incoming.comp χ.germ = B.incoming.comp χ'.germ) : χ = χ' := by
  obtain ⟨κ, e, hκ⟩ := χ.exists_isMap
  obtain ⟨κ', e', hκ'⟩ := χ'.exists_isMap
  rw [e, e'] at h
  refine LineObject.Map.ext (e.trans (Eq.trans (Quot.sound ?_) e'.symm))
  exact LineObject.agreeNear_of_comp B.isIsometry_source B.injOn_source hκ.2.2.1 hκ'.2.2.1
    (Germ.mk_eq_mk_iff.1 h)

/-- A map to the outgoing object of a bordism is determined by its composite with the map of this
object to the bordism. -/
theorem eq_of_outgoing_comp (B : LineBordism Y₀ Y₁) {χ χ' : LineObject.Map f Y' Y₁}
    (h : B.outgoing.comp χ.germ = B.outgoing.comp χ'.germ) : χ = χ' := by
  obtain ⟨κ, e, hκ⟩ := χ.exists_isMap
  obtain ⟨κ', e', hκ'⟩ := χ'.exists_isMap
  rw [e, e'] at h
  refine LineObject.Map.ext (e.trans (Eq.trans (Quot.sound ?_) e'.symm))
  exact LineObject.agreeNear_of_comp B.isIsometry_target B.injOn_target hκ.2.2.1 hκ'.2.2.1
    (Germ.mk_eq_mk_iff.1 h)

/-- A map of bordisms is determined by the map of the families. -/
theorem Map.ext_onFamily {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} {φ ψ : Map f B' B}
    (h : φ.onFamily = ψ.onFamily) : φ = ψ :=
  Map.ext h
    (B.eq_of_incoming_comp (φ.incoming_comp.trans ((congrArg (Germ.comp · _) h).trans
      ψ.incoming_comp.symm)))
    (B.eq_of_outgoing_comp (φ.outgoing_comp.trans ((congrArg (Germ.comp · _) h).trans
      ψ.outgoing_comp.symm)))

end LineBordism

end Supermanifold

end
