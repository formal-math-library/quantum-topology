/-
The interior of the chambers, given absorption.
-/
import Canon.Lemmas.Manifold3.ColourCover.Chambers.Root
import Canon.Lemmas.TopManifold.CoverPush

/-!
# The interior of the chambers

Suppose that for every compact set of interior points the interior of the manifold is homeomorphic
to the interior of the quotient of the chambers by the deck group, by a map that is the first
chamber on the compact set. Pushing the manifold into such a set, the interior of the manifold
covers the interior of the colour cover homotopically to the first copy, and the homeomorphism
lifts to the points over the interiors, so the chambers are simply connected.

## Main results

* `Manifold3.ColourPattern.exists_coveringMap_interior`: the covering of the interiors.
* `Manifold3.ColourPattern.nonempty_homeomorph_interior`: the lifted homeomorphism.
* `Manifold3.ColourPattern.simplyConnectedSpace_chambers`: the chambers are simply connected.
-/

noncomputable section

open Set Topology TopManifold CoxeterExtension
open scoped unitInterval

namespace Manifold3.ColourPattern

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] [CompactSpace N]
  [T2Space W] [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
  {P : ColourPattern N} {p : W → N}

/-- **The interior of the manifold covers the interior of the colour cover**, homotopically to
the first copy. -/
theorem exists_coveringMap_interior (hN : IsTopologicalManifold 3 N) (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b)
    (habs : ∀ K : Set N, IsCompact K → Disjoint K (boundary 3 N) →
      ∃ T : ↥(boundary 3 N)ᶜ ≃ₜ ↥(P.rootCover p ⁻¹' (boundary 3 P.Cover)ᶜ),
        ∀ w (h : p w ∉ boundary 3 N), p w ∈ K →
          (T ⟨p w, h⟩).1 = P.toRoot p (P.chamber p 1 w)) :
    ∃ c : C(↥(boundary 3 N)ᶜ, ↥(boundary 3 P.Cover)ᶜ), IsCoveringMap c ∧
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(boundary 3 P.Cover)ᶜ, P.Cover)).comp c).Homotopic
        ⟨fun x => Cover.mk P x.1 fun _ => false,
          P.continuous_mk.comp (continuous_subtype_val.prodMk continuous_const)⟩ := by
  have := hN.t2Space
  obtain ⟨G, hG0, hG1, hG, -, -⟩ := exists_push_fixing hN isCompact_empty (empty_disjoint _)
  obtain ⟨T, hT⟩ := habs (range fun x => G (x, 1)) (isCompact_range (by fun_prop))
    (disjoint_left.2 (by rintro _ ⟨x, rfl⟩; exact hG1 x))
  let c : C(↥(boundary 3 N)ᶜ, ↥(boundary 3 P.Cover)ᶜ) :=
    ⟨(boundary 3 P.Cover)ᶜ.restrictPreimage (P.rootCover p) ∘ T,
      ((isCoveringMap_rootCover hp hps hcol).restrictPreimage _).continuous.comp T.continuous⟩
  refine ⟨c, ((isCoveringMap_rootCover hp hps hcol).restrictPreimage _).comp_homeomorph T, ?_⟩
  let r : C(↥(boundary 3 N)ᶜ, ↥(boundary 3 N)ᶜ) := ⟨fun x => ⟨G (x.1, 1), hG1 _⟩, by fun_prop⟩
  have hr : ContinuousMap.Homotopic (ContinuousMap.id _) r := ⟨{
    toFun := fun q => ⟨G (q.2.1, q.1), hG _ q.2.2 q.1⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun x => Subtype.ext (hG0 x.1)
    map_one_left := fun x => rfl }⟩
  set val : C(↥(boundary 3 P.Cover)ᶜ, P.Cover) := ⟨Subtype.val, continuous_subtype_val⟩
  set j : C(↥(boundary 3 N)ᶜ, P.Cover) := ⟨fun x => Cover.mk P x.1 fun _ => false,
    P.continuous_mk.comp (continuous_subtype_val.prodMk continuous_const)⟩
  have hcj : (val.comp c).comp r = j.comp r := ContinuousMap.ext fun x => by
    obtain ⟨w, hw⟩ := hps (G (x.1, 1))
    have h1 := hT w (hw ▸ hG1 _) (hw ▸ mem_range_self _)
    show P.rootCover p (T ⟨G (x.1, 1), hG1 _⟩).1 = Cover.mk P (G (x.1, 1)) fun _ => false
    have he : (⟨G (x.1, 1), hG1 _⟩ : ↥(boundary 3 N)ᶜ) = ⟨p w, hw ▸ hG1 _⟩ := Subtype.ext hw.symm
    rw [he, h1, rootCover_toRoot, toCover_chamber, parity_one, hw]
  have h1 : (val.comp c).Homotopic ((val.comp c).comp r) := by
    simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl (val.comp c)).comp hr
  have h2 : (j.comp r).Homotopic j := by
    simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl j).comp hr.symm
  exact h1.trans (hcj ▸ h2)

/-- **The points over the interiors agree**: the homeomorphism of the interiors lifts to the
covering space and the chambers. -/
theorem nonempty_homeomorph_interior (hN : IsTopologicalManifold 3 N) (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b)
    (habs : ∀ K : Set N, IsCompact K → Disjoint K (boundary 3 N) →
      ∃ T : ↥(boundary 3 N)ᶜ ≃ₜ ↥(P.rootCover p ⁻¹' (boundary 3 P.Cover)ᶜ),
        ∀ w (h : p w ∉ boundary 3 N), p w ∈ K →
          (T ⟨p w, h⟩).1 = P.toRoot p (P.chamber p 1 w)) :
    Nonempty (↥(p ⁻¹' (boundary 3 N)ᶜ) ≃ₜ ↥(P.toCover p ⁻¹' (boundary 3 P.Cover)ᶜ)) := by
  have := hN.t2Space
  obtain ⟨H, -, hH1, -, -, -, ⟨L, hL, hLb, hHL⟩, hHcomm⟩ :=
    exists_push_covering hN hp isCompact_empty (empty_disjoint _)
  obtain ⟨T, hT⟩ := habs L hL (disjoint_left.2 fun x hx => hLb hx)
  set A := p ⁻¹' (boundary 3 N)ᶜ
  set S := P.toCover p ⁻¹' (boundary 3 P.Cover)ᶜ
  have hA : IsOpen A := ((isClosed_boundary_of_forall_exists_chart
    fun x => hN.exists_halfSpace_chart x).isOpen_compl).preimage hp.continuous
  have hqc := isQuotientCoveringMap_toCover hp hps hcol
  have hr := isCoveringMap_rootCover (P := P) hp hps hcol
  have hS : IsOpen S := ((isClosed_boundary_of_forall_exists_chart
    P.exists_halfSpace_chart_cover).isOpen_compl).preimage hqc.isCoveringMap.continuous
  have := simplyConnectedSpace_preimage_compl_boundary hN hp
  have := hA.locallyPathConnectedSpace
  -- the map to lift, and its lift
  let π : C(A, ↥(boundary 3 N)ᶜ) :=
    ⟨(boundary 3 N)ᶜ.restrictPreimage p, (hp.restrictPreimage _).continuous⟩
  let t : C(A, P.RootQuotient p) :=
    ⟨fun a => (T (π a)).1, continuous_subtype_val.comp (T.continuous.comp π.continuous)⟩
  obtain ⟨w₀⟩ : Nonempty W := inferInstance
  set a₀ : A := ⟨H (w₀, 1), hH1 w₀⟩
  have hta₀ : ∀ e, t ⟨H (e, 1), hH1 e⟩ = P.toRoot p (P.chamber p 1 (H (e, 1))) :=
    fun e => hT _ (hH1 e) (hHL e)
  obtain ⟨Φ, ⟨hΦ0, hΦ⟩, -⟩ := hqc.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨P.rootCover p ∘ t, hr.continuous.comp t.continuous⟩ a₀ (P.chamber p 1 a₀.1)
    (by
      show P.toCover p (P.chamber p 1 a₀.1) = P.rootCover p (t a₀)
      rw [show t a₀ = _ from hta₀ w₀, rootCover_toRoot])
  have hΦr : ∀ a, P.toRoot p (Φ a) = t a := congrFun <| hr.eq_of_comp_eq
    (continuous_quotient_mk'.comp Φ.continuous) t.continuous
    (funext fun a => congrFun hΦ a) a₀ (by
      show P.toRoot p (Φ a₀) = t a₀
      rw [hΦ0]
      exact (hta₀ w₀).symm)
  -- on the pushed points the lift is the first chamber
  have hΦH : ∀ e, Φ ⟨H (e, 1), hH1 e⟩ = P.chamber p 1 (H (e, 1)) := congrFun <|
    hqc.isCoveringMap.eq_of_comp_eq (Φ.continuous.comp (by fun_prop))
      ((MirrorSpace.continuous_cell 1).comp (by fun_prop))
      (funext fun e => (congrFun hΦ _).trans (by
        show P.rootCover p (t ⟨H (e, 1), hH1 e⟩) = P.toCover p (P.chamber p 1 (H (e, 1)))
        rw [hta₀, rootCover_toRoot]))
      w₀ hΦ0
  -- so it commutes with deck transformations
  have hmem : ∀ (δ : Port.deckTransformations p) {w : W}, w ∈ A → δ • w ∈ A := fun δ w hw => by
    show p (δ.1 w) ∉ _
    rw [δ.2 w]
    exact hw
  have heq : ∀ (δ : Port.deckTransformations p) (a : A),
      Φ ⟨δ • a.1, hmem δ a.2⟩ = incl (P.isInvariant_faceGraph p) δ • Φ a := fun δ => congrFun <|
    hqc.isCoveringMap.eq_of_comp_eq (Φ.continuous.comp (by fun_prop))
      ((continuous_const_smul (incl (P.isInvariant_faceGraph p) δ)).comp Φ.continuous)
      (funext fun a => by
        show P.toCover p (Φ _) = P.toCover p (_ • Φ a)
        rw [toCover_smul (rootGroup_le_Even ⟨δ, rfl⟩)]
        refine (congrFun hΦ _).trans (Eq.trans ?_ (congrFun hΦ a).symm)
        refine congrArg (fun x => P.rootCover p (T x).1) (Subtype.ext ?_)
        exact δ.2 a.1)
      a₀ (by
        have hδH : δ • H (w₀, 1) = H (δ • w₀, 1) :=
          (hHcomm ⟨δ.1, δ.1.continuous⟩ (funext δ.2) w₀ 1).symm
        show Φ ⟨δ • H (w₀, 1), _⟩ = incl (P.isInvariant_faceGraph p) δ • Φ a₀
        rw [hΦ0, incl_smul_chamber, map_one]
        calc Φ ⟨δ • H (w₀, 1), _⟩ = Φ ⟨H (δ • w₀, 1), hH1 _⟩ := congrArg Φ (Subtype.ext hδH)
          _ = P.chamber p 1 (δ • H (w₀, 1)) := by rw [hΦH, hδH])
  have hΦS : ∀ a, Φ a ∈ S := fun a => by
    show P.toCover p (Φ a) ∉ boundary 3 P.Cover
    rw [← rootCover_toRoot, hΦr]
    exact (T (π a)).2
  let F : A → S := fun a => ⟨Φ a, hΦS a⟩
  have hFl : IsLocalHomeomorph F := by
    refine IsLocalHomeomorph.of_comp (g := P.toCover p ∘ Subtype.val) ?_
      (hqc.isCoveringMap.isLocalHomeomorph.comp hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      (Φ.continuous.subtype_mk _)
    have : P.toCover p ∘ Subtype.val ∘ F = P.rootCover p ∘ Subtype.val ∘ T ∘ π :=
      funext fun a => congrFun hΦ a
    rw [show (P.toCover p ∘ Subtype.val) ∘ F = _ from this]
    have hU : IsOpen (boundary 3 P.Cover)ᶜ :=
      (isClosed_boundary_of_forall_exists_chart P.exists_halfSpace_chart_cover).isOpen_compl
    exact hr.isLocalHomeomorph.comp
      ((hU.preimage hr.continuous).isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
        (T.isLocalHomeomorph.comp (hp.restrictPreimage _).isLocalHomeomorph))
  refine ⟨hFl.toHomeomorphOfBijective ⟨fun a b hab => ?_, fun s => ?_⟩⟩
  · have hab : Φ a = Φ b := congrArg Subtype.val hab
    have hpab : p b.1 = p a.1 := by
      have h := T.injective (Subtype.ext ((hΦr b).symm.trans ((congrArg _ hab.symm).trans (hΦr a))))
      exact congrArg Subtype.val h
    obtain ⟨δ, hδ⟩ := Port.exists_deckTransformation_apply_eq hp hpab
    have h := heq δ a
    rw [show (⟨δ • a.1, hmem δ a.2⟩ : A) = b from Subtype.ext hδ, ← hab] at h
    have := hqc.isCancelSMul
    have h1 : (⟨incl (P.isInvariant_faceGraph p) δ, rootGroup_le_Even ⟨δ, rfl⟩⟩ : P.Even p) = 1 :=
      IsCancelSMul.right_cancel _ _ (Φ a) (h.symm.trans (one_smul _ _).symm)
    have hδ1 : δ = 1 := by
      simpa [incl] using congrArg (fun z : P.Even p => z.1.right) h1
    rw [hδ1, one_smul] at hδ
    exact Subtype.ext hδ
  · obtain ⟨x, hx⟩ := T.surjective ⟨P.toRoot p s.1, s.2⟩
    obtain ⟨w, hw⟩ := hps x.1
    set a : A := ⟨w, show p w ∉ boundary 3 N from hw ▸ x.2⟩
    have ha : P.toRoot p s.1 = P.toRoot p (Φ a) := by
      rw [hΦr a, show t a = (T x).1 from congrArg (fun y => (T y).1) (Subtype.ext hw), hx]
    obtain ⟨δ, hδ⟩ := toRoot_eq_iff.1 ha
    exact ⟨⟨δ • a.1, hmem δ a.2⟩, Subtype.ext ((heq δ a).trans hδ)⟩

/-- **The chambers are simply connected.** -/
theorem simplyConnectedSpace_chambers (hN : IsTopologicalManifold 3 N) (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b)
    (habs : ∀ K : Set N, IsCompact K → Disjoint K (boundary 3 N) →
      ∃ T : ↥(boundary 3 N)ᶜ ≃ₜ ↥(P.rootCover p ⁻¹' (boundary 3 P.Cover)ᶜ),
        ∀ w (h : p w ∉ boundary 3 N), p w ∈ K →
          (T ⟨p w, h⟩).1 = P.toRoot p (P.chamber p 1 w)) :
    SimplyConnectedSpace (P.Chambers p) := by
  have := hN.t2Space
  have := simplyConnectedSpace_preimage_compl_boundary hN hp
  obtain ⟨e⟩ := nonempty_homeomorph_interior hN hp hps hcol habs
  exact simplyConnectedSpace_of_preimage_compl_boundary P.isTopologicalManifold_cover
    (isQuotientCoveringMap_toCover hp hps hcol).isCoveringMap
    e.symm.toHomotopyEquiv.simplyConnectedSpace

end Manifold3.ColourPattern

end
