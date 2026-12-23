/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Cocycle.Cover
import Canon.Lemmas.NormalSurfaces.Haken.LiftGluing
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Section
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Edge cocycles of the lifted gluing are exact

The gluing of the copies of the tetrahedra by the translations of the faces in the fundamental
group of the glued space is a simply connected one.  An edge cocycle on it changes the sheet
between two points over one image by amounts that form a cocycle over the fundamental group, and a
section of that cocycle gives each copy the sheet that makes the edge cocycle exact.

* `NormalSurfaces.Haken.sheetChange`: the change of the sheet.
* `NormalSurfaces.Haken.isExactCocycle_liftGluing`: edge cocycles of the lift are exact.
-/

open Filter Set Topology TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {g : TetrahedralGluing τ} [PathConnectedSpace g.space] {x₀ : g.space}
  {A : Type} [AddCommGroup A] {c : τ × FundamentalGroup g.space x₀ → Fin 4 → Fin 4 → A}
  (hc : IsEdgeCocycle
    (liftGluing g (faceTranslation x₀) (isEdgePlaced_faceTranslation x₀).mul_partner) c)

/-- The points over one image lie in sheets of the covering of a cocycle of the lift. -/
theorem exists_lift_sheetPoint {a b : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk g.Glued a = Quot.mk g.Glued b) (k : FundamentalGroup g.space x₀) (r : A) :
    ∃ r', hc.sheetPoint (a.1, k) r a.2 = hc.sheetPoint (b.1, k * shift x₀ a b) r' b.2 := by
  let S : Set (Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
    {s | ∃ r', hc.sheetPoint (a.1, k) r a.2 = hc.sheetPoint (s.1, k * shift x₀ a s) r' s.2}
  refine TetrahedralGluing.mem_of_mk_eq (S := S) ?_
    (⟨r, by rw [show shift x₀ a a = 1 from mul_inv_cancel _, mul_one]⟩ : a ∈ S) h
  rintro p ⟨r', hp⟩ q ⟨i, hi, hq, hx⟩
  have hq' : q = gluedPoint g (p.1, i) p.2 := Sigma.ext hq.symm (heq_of_eq (by
    ext m
    obtain ⟨m, rfl⟩ := (g.vertexMap (p.1, i)).surjective m
    simpa [gluedPoint] using hx m))
  have hσ : shift x₀ a q = shift x₀ a p * faceTranslation x₀ (p.1, i) := by
    rw [← shift_gluedPoint x₀ (f := (p.1, i)) hi, ← hq']
    unfold shift
    group
  obtain ⟨r'', hr⟩ := hc.exists_sheetPoint_of_glued (p := ⟨(p.1, k * shift x₀ a p), p.2⟩)
    (q := ⟨(q.1, k * shift x₀ a q), q.2⟩)
    ⟨i, hi, Prod.ext hq (by rw [hσ, ← mul_assoc]; rfl), hx⟩ r'
  exact ⟨r'', hp.trans hr⟩

open Classical in
/-- The change of the sheet from a point to another over its image. -/
noncomputable def sheetChange (a b : OverPoint g univ) (k : FundamentalGroup g.space x₀) :
    Multiplicative A :=
  if e : a.image = b.image then
    .ofAdd (exists_lift_sheetPoint hc (congrArg Subtype.val e) k 0).choose
  else 1

/-- The change of the sheet leads from a point to the other in every sheet. -/
theorem sheetPoint_sheetChange {a b : OverPoint g univ} (e : a.image = b.image)
    (k : FundamentalGroup g.space x₀) (r : A) :
    hc.sheetPoint (a.1.1, k) r a.1.2 = hc.sheetPoint (b.1.1, k * shift x₀ a.1 b.1)
      (r + (sheetChange hc a b k).toAdd) b.1.2 := by
  have h := congrArg (hc.translate r)
    (exists_lift_sheetPoint hc (congrArg Subtype.val e) k 0).choose_spec
  rw [sheetChange, dif_pos e]
  simpa [IsEdgeCocycle.translate] using h

variable (hrev : g.HasNoReversedEdge)
include hrev

/-- The change of the sheet is the only one that leads from the point to the other. -/
theorem sheetChange_unique {a b : OverPoint g univ} (e : a.image = b.image)
    {k : FundamentalGroup g.space x₀} {r r' : A}
    (h : hc.sheetPoint (a.1.1, k) r a.1.2 =
      hc.sheetPoint (b.1.1, k * shift x₀ a.1 b.1) r' b.1.2) :
    r' = r + (sheetChange hc a b k).toAdd :=
  hc.eq_of_sheetPoint_eq (hasNoReversedEdge_liftGluing _ hrev)
    (h.symm.trans (sheetPoint_sheetChange hc e k r))

/-- The changes of the sheet form a cocycle over the fundamental group. -/
theorem sheetChange_mul {a b d : OverPoint g univ} (e : a.image = b.image)
    (e' : b.image = d.image) (k : FundamentalGroup g.space x₀) :
    sheetChange hc a b k * sheetChange hc b d (k * shift x₀ a.1 b.1) = sheetChange hc a d k := by
  have h := (sheetPoint_sheetChange hc e k 0).trans (sheetPoint_sheetChange hc e' _ _)
  rw [mul_assoc, show shift x₀ a.1 b.1 * shift x₀ b.1 d.1 = shift x₀ a.1 d.1 by
    unfold shift; group] at h
  refine Multiplicative.toAdd.injective ?_
  simpa using sheetChange_unique hc hrev (e.trans e') h

/-- The change of the sheet is constant near each pair of points with one image. -/
theorem eventually_sheetChange_eq (hs : SemilocallySimplyConnected g.space)
    {a b : OverPoint g univ} (e : a.image = b.image) :
    ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b, p.1.image = p.2.image →
      sheetChange hc p.1 p.2 = sheetChange hc a b := by
  let X := Σ _ : τ, stdSimplex ℝ (Fin 4)
  have hsnd : Continuous fun p : X => p.2 := continuous_sigma fun _ => continuous_id
  have htet : ∀ u : X, ∀ᶠ p in 𝓝 u, p.1 = u.1 := fun u =>
    (isOpen_sigma_iff.2 fun i => isOpen_const (p := i = u.1) :
      IsOpen {p : X | p.1 = u.1}).mem_nhds rfl
  have hne : ∀ᶠ p in 𝓝 a.1, ∀ m, (a.1.2 : Fin 4 → ℝ) m ≠ 0 → (p.2 : Fin 4 → ℝ) m ≠ 0 :=
    eventually_all.2 fun m => by
      by_cases hm : (a.1.2 : Fin 4 → ℝ) m = 0
      · exact Eventually.of_forall fun p h => absurd hm h
      · exact ((((continuous_apply m).comp continuous_subtype_val).comp
          hsnd).continuousAt.eventually_ne hm).mono fun p h _ => h
  have hperm : ∀ᶠ p in 𝓝 a.1 ×ˢ 𝓝 b.1, ∀ σ : Equiv.Perm (Fin 4),
      p.2.2 = relabelPoint σ⁻¹ p.1.2 → b.1.2 = relabelPoint σ⁻¹ a.1.2 :=
    eventually_all.2 fun σ => by
      by_cases hσ : b.1.2 = relabelPoint σ⁻¹ a.1.2
      · exact Eventually.of_forall fun p _ => hσ
      · rw [← nhds_prod_eq]
        filter_upwards [(isOpen_ne_fun (hsnd.comp continuous_snd)
          ((continuous_relabelPoint σ⁻¹).comp (hsnd.comp continuous_fst))).mem_nhds
            (show (a.1, b.1) ∈ {p : X × X | p.2.2 ≠ relabelPoint σ⁻¹ p.1.2} from hσ)]
          with p hp h using absurd h hp
  have hall := ((eventually_shift_eq x₀ hs (congrArg Subtype.val e)).and
    ((((htet a.1).and hne).prod_mk (htet b.1)).and hperm))
  filter_upwards [((continuous_subtype_val.tendsto a).prodMap
    (continuous_subtype_val.tendsto b)).eventually hall] with p hp hpe
  obtain ⟨hshift, ⟨⟨hpa, hzero⟩, hpb⟩, hlink⟩ := hp
  funext k
  have h := sheetPoint_sheetChange hc hpe k 0
  obtain ⟨σ, Z, hl, hZ, hσ⟩ := hc.cover.exists_isLinkedBy h
  have ha := hl a.1.2 fun m hm => by
    by_contra h0
    exact hzero m h0 (hZ m hm)
  rw [← hlink σ hσ] at ha
  dsimp only [Prod.map_fst, Prod.map_snd] at ha hpa hpb hshift
  rw [hpa, hpb, hshift (congrArg Subtype.val hpe)] at ha
  refine Multiplicative.toAdd.injective ?_
  simpa using sheetChange_unique hc hrev e ha

omit hrev in
/-- **Every edge cocycle of the lifted gluing is exact.** -/
theorem isExactCocycle_liftGluing [Finite τ] (hs : SemilocallySimplyConnected g.space)
    (hrev : g.HasNoReversedEdge) (hc : IsEdgeCocycle
      (liftGluing g (faceTranslation x₀) (isEdgePlaced_faceTranslation x₀).mul_partner) c) :
    IsExactCocycle
      (liftGluing g (faceTranslation x₀) (isEdgePlaced_faceTranslation x₀).mul_partner) c := by
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 4)) :=
    (convex_stdSimplex ℝ (Fin 4)).locallyPathConnectedSpace
  have : PreconnectedSpace (stdSimplex ℝ (Fin 4)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 4)).isPreconnected
  have : LocallyPathConnectedSpace (univ : Set g.space) :=
    isOpen_univ.locallyPathConnectedSpace
  have hinj : ∀ (x : (univ : Set g.space)) (γ : Path x x),
      (γ.map continuous_subtype_val).Homotopic (Path.refl x.1) → γ.Homotopic (Path.refl x) :=
    fun x γ h => by
      have h' := h.map (⟨fun y => ⟨y, mem_univ y⟩, continuous_id.subtype_mk _⟩ :
        C(g.space, (univ : Set g.space)))
      exact h'

  obtain ⟨L, hL, hloc⟩ := exists_section x₀ hs hinj (sheetChange hc)
    (fun a b d e e' k => sheetChange_mul hc hrev e e' k)
    (fun a b e => eventually_sheetChange_eq hc hrev hs e) isClosed_univ
  have hconst : ∀ t z z', L ⟨⟨t, z⟩, mem_univ _⟩ = L ⟨⟨t, z'⟩, mem_univ _⟩ := fun t =>
    IsLocallyConstant.apply_eq_of_preconnectedSpace <| (IsLocallyConstant.iff_eventually_eq _).2
      fun z => ((continuous_sigmaMk (i := t)).subtype_mk
        fun _ => mem_univ _).continuousAt.eventually
        (hloc ⟨⟨t, z⟩, mem_univ _⟩)
  let e : τ × FundamentalGroup g.space x₀ → A := fun T =>
    (L ⟨⟨T.1, stdSimplex.barycenter⟩, mem_univ _⟩ T.2).toAdd
  refine ⟨fun T i => e T + c T 0 i, fun F i hi => ?_, fun T i j => ?_⟩
  · obtain ⟨⟨t, k⟩, f⟩ := F
    let a : OverPoint g univ := ⟨⟨t, faceCentre f⟩, mem_univ _⟩
    let b : OverPoint g univ := ⟨gluedPoint g (t, f) (faceCentre f), mem_univ _⟩
    have hab : a.image = b.image :=
      Subtype.ext (mk_gluedPoint (f := (t, f)) (faceCentre_apply_self f))
    have hσ : shift x₀ a.1 b.1 = faceTranslation x₀ (t, f) := rfl
    have hT : (sheetChange hc a b k).toAdd = hc.shift ((t, k), f) := by
      refine ((zero_add _).symm.trans (sheetChange_unique hc hrev hab (r := 0) (r' := 0 +
        hc.shift ((t, k), f)) ?_).symm).trans (zero_add _)
      exact Quot.sound ⟨f, faceCentre_apply_self f, rfl, fun m => by
        simp [a, b, gluedPoint, IsEdgeCocycle.cover, liftGluing]⟩
    have h := congrArg Multiplicative.toAdd (hL a b hab k)
    rw [toAdd_mul, hT, hσ, hconst t (faceCentre f) stdSimplex.barycenter,
      hconst _ b.1.2 stdSimplex.barycenter] at h
    show e ((g.partner (t, f)).1, k * faceTranslation x₀ (t, f)) +
      c ((g.partner (t, f)).1, k * faceTranslation x₀ (t, f)) 0 (g.vertexMap (t, f) i) =
        e (t, k) + c (t, k) 0 i
    rw [show e ((g.partner (t, f)).1, k * faceTranslation x₀ (t, f)) =
      e (t, k) + hc.shift ((t, k), f) from h, hc.shift_eq hi]
    show _ + (_ - c _ 0 (g.vertexMap (t, f) i)) + c _ 0 (g.vertexMap (t, f) i) = _
    rw [liftGluing_partner]
    abel
  · simp only
    rw [← hc.add T 0 i j]
    abel

end NormalSurfaces.Haken
