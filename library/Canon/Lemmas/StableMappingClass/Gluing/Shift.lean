/-
Extendable diffeomorphisms are isotopic to diffeomorphisms that are the identity near the boundary.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.FamilyIsotopy
import Canon.Lemmas.StableMappingClass.Gluing.InwardFlow

/-!
# Shifting an extendable diffeomorphism into the interior

Let `e : S → X` be an orientation-preserving closed embedding of compact surfaces whose image
misses the boundary of `X`, and let `f'` be a diffeomorphism of `X` which is the identity off the
image of `e` and restricts to `f` on `S`.  Conjugating `f'` by the inward flow gives an isotopy of
such pairs from `(f, f')` to a pair in which `f` is the identity near the boundary.

## Main results

* `StableMappingClass.exists_restrictFamily`: families that are the identity off the image
  restrict to families of diffeomorphisms of `S`.
* `StableMappingClass.exists_nearFixing_mk_eq_extendHom`: the shift.
* `StableMappingClass.exists_nearFixing_isotopic_extendHom`: the shift fixes what is outside.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {o' : Manifold.Orientation I' X} {e : S → X}

omit [Nonempty S] [CompactSpace S] [T2Space X] [IsManifold (𝓡∂ 2) ∞ S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace S] in
/-- A member of the diffeomorphism group which is the identity off a set carries it into itself. -/
theorem apply_mem_range_of_fixes (G : Surface.diffeoGroup o' (∅ : Set X))
    (hG : ∀ q ∉ range e, (G : X ≃ₜ X) q = q) (x : S) : (G : X ≃ₜ X) (e x) ∈ range e :=
  by_contra fun h => h ⟨x, ((G : X ≃ₜ X).injective (hG _ h)).symm⟩

/-- **Restriction of families.**  A smooth family of diffeomorphisms of `X` which are the
identity off the image of `e` and on the image of `∂S` restricts to a smooth family of
diffeomorphisms of `S` fixing the boundary, once one member preserves orientation. -/
theorem exists_restrictFamily (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (he : Injective e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ 2) I' e x))
    {G : ℝ → Surface.diffeoGroup o' (∅ : Set X)}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I') I' ∞ fun p : ℝ × X => (G p.1 : X ≃ₜ X) p.2)
    (hGf : ∀ t, ∀ q ∉ range e, (G t : X ≃ₜ X) q = q)
    (hGb : ∀ t, ∀ b ∈ (𝓡∂ 2).boundary S, (G t : X ≃ₜ X) (e b) = e b)
    {f : Surface.diffeoGroup o (∅ : Set S)}
    (hf : ∀ x, (G 0 : X ≃ₜ X) (e x) = e ((f : S ≃ₜ S) x)) :
    ∃ g : ℝ → Surface.diffeoGroup o (∅ : Set S),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S => (g p.1 : S ≃ₜ S) p.2) ∧
      (∀ t x, e ((g t : S ≃ₜ S) x) = (G t : X ≃ₜ X) (e x)) ∧ g 0 = f := by
  set r : ℝ → S → S := fun t x => invFun e ((G t : X ≃ₜ X) (e x)) with hr
  set r' : ℝ → S → S := fun t x => invFun e ((G t : X ≃ₜ X).symm (e x)) with hr'
  have hr1 : ∀ t x, e (r t x) = (G t : X ≃ₜ X) (e x) := fun t x =>
    invFun_eq (apply_mem_range_of_fixes (G t) (hGf t) x)
  have hGf' : ∀ t, ∀ q ∉ range e, ((G t)⁻¹ : Surface.diffeoGroup o' (∅ : Set X)).1 q = q :=
    fun t q hq => (G t : X ≃ₜ X).symm_apply_eq.2 (hGf t q hq).symm
  have hr1' : ∀ t x, e (r' t x) = (G t : X ≃ₜ X).symm (e x) := fun t x =>
    invFun_eq (apply_mem_range_of_fixes (G t)⁻¹ (hGf' t) x)
  have hinv := contMDiffOn_invFun hes he hed
  have hjoint : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S => r p.1 p.2) :=
    hinv.comp_contMDiff (hG.comp (contMDiff_fst.prodMk (hes.comp contMDiff_snd)))
      fun p => apply_mem_range_of_fixes (G p.1) (hGf p.1) p.2
  have hsm : ∀ t, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (r t) := fun t =>
    hjoint.comp (contMDiff_const.prodMk contMDiff_id)
  have hsm' : ∀ t, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (r' t) := fun t =>
    hinv.comp_contMDiff
      ((Surface.contMDiff_symm_of_mem_diffeoGroup (G t).2).comp hes)
      fun x => apply_mem_range_of_fixes (G t)⁻¹ (hGf' t) x
  let D : ℝ → S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S := fun t =>
    { toFun := r t
      invFun := r' t
      left_inv := fun x => he (by rw [hr1', hr1, Homeomorph.symm_apply_apply])
      right_inv := fun x => he (by rw [hr1, hr1', Homeomorph.apply_symm_apply])
      contMDiff_toFun := hsm t
      contMDiff_invFun := hsm' t }
  have h0 : r 0 = (f : S ≃ₜ S) := funext fun x => he (by rw [hr1, hf])
  have hpres : ∀ t, o.Preserves o (r t) :=
    Manifold.Orientation.preserves_of_family o hjoint
      (fun t p => (((D t).isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).bijective)
      (by rw [h0]; exact f.2.1.1.2.2)
  refine ⟨fun t => ⟨(D t).toHomeomorph, ⟨⟨hsm t, hsm' t, hpres t⟩, fun b hb =>
    he ((hr1 t b).trans (hGb t b hb))⟩, image_empty _⟩, hjoint, hr1, ?_⟩
  exact Subtype.ext (Homeomorph.ext fun x => congrFun h0 x)

variable [CompactSpace X]

/-- **The shift, through maps fixing the outside.**  A diffeomorphism `f` of `S` with a smooth
extension `f'` by the identity has the class of a `k` that is the identity near the boundary, and
`f'` is isotopic to the extension of `k` through diffeomorphisms that are the identity off the
image of `S`. -/
theorem exists_nearFixing_isotopic_extendHom (hcl : IsClosedEmbedding e)
    (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (heo : o.Preserves o' e)
    (hd : Disjoint (range e) (I'.boundary X))
    (f : Surface.diffeoGroup o (∅ : Set S)) (f' : Surface.diffeoGroup o' (∅ : Set X))
    (hff' : ∀ p, (f' : X ≃ₜ X) (e p) = e ((f : S ≃ₜ S) p))
    (hf' : ∀ q ∉ range e, (f' : X ≃ₜ X) q = q) :
    ∃ k : nearFixing o,
      (QuotientGroup.mk ⟨k, nearFixing_le k.2⟩ : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f ∧
      Surface.SmoothIsotopicThrough I'
        (Surface.diffeoGroup o' (∅ : Set X) ⊓ Homeomorph.fixing (range e)ᶜ) (f' : X ≃ₜ X)
        (extendHom hes hcl.injective (bijective_mfderiv_of_preserves heo) heo k : X ≃ₜ X) := by
  have hed := bijective_mfderiv_of_preserves heo
  obtain ⟨Θ, hΘ, hΘ0, hΘg, hΘb, hstay, hin⟩ := exists_inwardFlow hcl hes heo hd
  set σ : ℝ → ℝ := SmoothReparam.step 0 1 with hσ
  have hσ0 : σ 0 = 0 := SmoothReparam.step_of_le zero_lt_one le_rfl
  have hσ1 : σ 1 = 1 := SmoothReparam.step_of_ge zero_lt_one le_rfl
  have hσnn : ∀ t, 0 ≤ σ t := fun t => SmoothReparam.step_nonneg _ _ _
  have hneg : ∀ a y, Θ a (Θ (-a) y) = y := fun a y => by rw [← hΘg, add_neg_cancel, hΘ0]
  have hneg' : ∀ a y, Θ (-a) (Θ a y) = y := fun a y => by rw [← hΘg, neg_add_cancel, hΘ0]
  have hΘs : ∀ a, ContMDiff I' I' ∞ (Θ a) := fun a =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let T : ℝ → X ≃ₘ^∞⟮I', I'⟯ X := fun a =>
    { toFun := Θ a
      invFun := Θ (-a)
      left_inv := hneg' a
      right_inv := hneg a
      contMDiff_toFun := hΘs a
      contMDiff_invFun := hΘs (-a) }
  have hTmem : ∀ a, (T a).toHomeomorph ∈ Surface.diffeoGroup o' (∅ : Set X) := fun a =>
    ⟨⟨⟨hΘs a, hΘs (-a), Manifold.Orientation.preserves_of_family o' hΘ
      (fun t p => (((T t).isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).bijective)
      (by rw [show Θ 0 = id from funext hΘ0]; exact Manifold.Orientation.Preserves.id o') a⟩,
      fun y hy => hΘb a y hy⟩, image_empty _⟩
  set G : ℝ → Surface.diffeoGroup o' (∅ : Set X) := fun t =>
    ⟨_, hTmem (σ t)⟩ * f' * (⟨_, hTmem (σ t)⟩)⁻¹ with hGdef
  have hGapp : ∀ t y, (G t : X ≃ₜ X) y = Θ (σ t) ((f' : X ≃ₜ X) (Θ (-σ t) y)) :=
    fun t y => rfl
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod I') I' ∞ fun p : ℝ × X => (G p.1 : X ≃ₜ X) p.2 := by
    have hs : ContMDiff (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, ℝ) ∞ fun p : ℝ × X => σ p.1 :=
      (SmoothReparam.contDiff_step 0 1).contMDiff.comp contMDiff_fst
    exact hΘ.comp (hs.prodMk ((Surface.contMDiff_of_mem_diffeoGroup f'.2).comp
      (hΘ.comp ((contDiff_neg.contMDiff.comp hs).prodMk contMDiff_snd))))
  -- outside the image, and where the flow comes from outside, nothing moves
  have hout : ∀ t y, Θ (-σ t) y ∉ range e → (G t : X ≃ₜ X) y = y := fun t y hy => by
    rw [hGapp, hf' _ hy, hneg]
  have hGf : ∀ t, ∀ q ∉ range e, (G t : X ≃ₜ X) q = q := fun t q hq =>
    hout t q fun h => hq (by simpa [hneg] using hstay (σ t) (hσnn t) _ h)
  have hGb : ∀ t, ∀ b ∈ (𝓡∂ 2).boundary S, (G t : X ≃ₜ X) (e b) = e b := fun t b hb => by
    rcases (hσnn t).eq_or_lt with h | h
    · rw [hGapp, ← h, neg_zero, hΘ0, hΘ0, hff', f.2.1.2 b hb]
    · exact hout t _ fun hr => hin (σ t) h _ hr ⟨b, hb, (hneg _ _).symm⟩
  have hG0 : G 0 = f' := Subtype.ext (Homeomorph.ext fun y => by
    rw [hGapp, hσ0, neg_zero, hΘ0, hΘ0])
  obtain ⟨g, hgs, hge, hg0⟩ := exists_restrictFamily hes hcl.injective hed hGs hGf hGb (f := f)
    fun x => by rw [hG0, hff']
  have hnear : ((g 1 : Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S) ∈ nearFixing o := by
    refine ⟨(g 1).2, fun b hb => ?_⟩
    have hC : IsClosed (Θ 1 '' range e) :=
      ((isCompact_range hes.continuous).image (hΘs 1).continuous).isClosed
    have hbC : e b ∉ Θ 1 '' range e := fun ⟨y, hy, h⟩ =>
      hin 1 one_pos y hy (h ▸ mem_image_of_mem e hb)
    filter_upwards [(hC.isOpen_compl.preimage hes.continuous).mem_nhds hbC] with x hx
    refine hcl.injective ((hge 1 x).trans (hout 1 _ fun h => hx ⟨_, h, ?_⟩))
    rw [hσ1, hneg]
  refine ⟨⟨_, hnear⟩, Surface.Mod.mk_eq_mk_iff.2 ?_,
    fun t => (G t : X ≃ₜ X), fun t => ⟨(G t).2, hGf t⟩, hGs, by simp only [hG0], ?_⟩
  · exact Surface.SmoothIsotopicThrough.symm
      ⟨fun t => (g t : S ≃ₜ S), fun t => (g t).2, hgs, by simp only [hg0], rfl⟩
  · refine Homeomorph.ext fun y => ?_
    rw [coe_extendHom, ← eq_extendMap hcl.injective (fun p => (hge 1 p).symm) (hGf 1)]

/-- **The shift.**  A diffeomorphism of `S` with a smooth extension by the identity has the class
of one that is the identity near the boundary, and so do the extensions. -/
theorem exists_nearFixing_mk_eq_extendHom (hcl : IsClosedEmbedding e)
    (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (heo : o.Preserves o' e)
    (hd : Disjoint (range e) (I'.boundary X))
    (f : Surface.diffeoGroup o (∅ : Set S)) (f' : Surface.diffeoGroup o' (∅ : Set X))
    (hff' : ∀ p, (f' : X ≃ₜ X) (e p) = e ((f : S ≃ₜ S) p))
    (hf' : ∀ q ∉ range e, (f' : X ≃ₜ X) q = q) :
    ∃ k : nearFixing o,
      (QuotientGroup.mk ⟨k, nearFixing_le k.2⟩ : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f ∧
      (QuotientGroup.mk (extendHom hes hcl.injective (bijective_mfderiv_of_preserves heo) heo k) :
        Surface.Mod o' (∅ : Set X)) = QuotientGroup.mk f' := by
  obtain ⟨k, hk, G, hG, hGs, h0, h1⟩ :=
    exists_nearFixing_isotopic_extendHom hcl hes heo hd f f' hff' hf'
  exact ⟨k, hk, Surface.Mod.mk_eq_mk_iff.2
    (Surface.SmoothIsotopicThrough.symm ⟨G, fun t => (hG t).1, hGs, h0, h1⟩)⟩

end StableMappingClass
