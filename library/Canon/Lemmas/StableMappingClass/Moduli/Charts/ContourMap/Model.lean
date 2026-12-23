/-
A cover by a model curve pulled back to another model curve by a map near the identity.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Determinacy
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ContourMap.Collar

/-!
# Models under a map near the identity

Let a biholomorphic map of model curves carry the function of the first to a function `G` on the
second and be near the identity on the collars.  It carries the inner part of each model into the
model of the same cut, so the same nodes are smoothed, and the critical points of `G` on the
models are the images of those of the first, all simple.

## Main definitions

* `CoverDiscs.modelPart`, `CoverDiscs.IsNearId`.

## Main results

* `CoverDiscs.IsNearId.exists_mem_model`, `CoverDiscs.IsNearId.sameNodes`.
* `CoverDiscs.deriv_modelValue_iff`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- In the plane the ramification of a holomorphic function is the order of the zero of its
derivative. -/
theorem deriv_of_ramification {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z)
    (hne : RiemannSurface.order (fun y => g y - g z) z ≠ ⊤) :
    0 ≤ ramification g z ∧ (deriv g z = 0 ↔ ramification g z ≠ 0) ∧
      (ramification g z = 1 → deriv (deriv g) z ≠ 0) := by
  have hs : AnalyticAt ℂ (fun y => g y - g z) z := hg.sub analyticAt_const
  rw [order_eq_of_plane, hs.meromorphicOrderAt_eq] at hne
  have hk := hg.analyticOrderAt_deriv_add_one
  cases hd : analyticOrderAt (deriv g) z with
  | top =>
    rw [hd, top_add] at hk
    rw [← hk] at hne
    simp at hne
  | coe k =>
    rw [hd] at hk
    have hr : ramification g z = k := by
      rw [ramification, order_eq_of_plane, hs.meromorphicOrderAt_eq, ← hk,
        show (k : ℕ∞) + 1 = ((k + 1 : ℕ) : ℕ∞) by push_cast; rfl, ENat.map_natCast]
      simp
    refine ⟨by omega, ?_, fun h1 h0 => ?_⟩
    · rw [hr, Nat.cast_ne_zero, ← hg.deriv.analyticOrderAt_ne_zero, hd, ne_eq, Nat.cast_eq_zero]
    · have h1' : k = 1 := by exact_mod_cast hr.symm.trans h1
      have hk2 := hg.deriv.analyticOrderAt_deriv_add_one
      have hz : deriv g z = 0 := by
        have : analyticOrderAt (deriv g) z ≠ 0 := by rw [hd, h1']; simp
        exact apply_eq_zero_of_analyticOrderAt_ne_zero this
      simp only [hz, sub_zero, hd, h1', Nat.cast_one] at hk2
      have h00 : analyticOrderAt (deriv (deriv g)) z ≠ 0 :=
        hg.deriv.deriv.analyticOrderAt_ne_zero.2 h0
      cases hd2 : analyticOrderAt (deriv (deriv g)) z with
      | top => simp [hd2] at hk2
      | coe l =>
        rw [hd2, ne_eq, Nat.cast_eq_zero] at h00
        rw [hd2] at hk2
        have : l + 1 = 1 := by exact_mod_cast hk2
        omega

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The part of the glued surface covered by one model. -/
def modelPart (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8) (p : Cut F.crit C.nodes) :
    Set (F.Carrier w hw) :=
  F.ofPiece w hw '' {y | (y : ℂ) - F.shift p ∈ pieceDom w p}

/-- The part covered by a model is open. -/
theorem isOpen_modelPart (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8)
    (p : Cut F.crit C.nodes) : IsOpen (F.modelPart w hw p) :=
  (F.isOpenMap_ofCore_ofPiece w hw).2 _ ((isOpen_pieceDom w p).preimage (by fun_prop))

variable {w w' : Param F.crit C.nodes n} {hw : ‖w‖ < 1 / 8} {hw' : ‖w'‖ < 1 / 8}

/-- No point is covered by two models. -/
theorem eq_of_mem_modelPart {p p' : Cut F.crit C.nodes} {x : F.Carrier w hw}
    (hp : x ∈ F.modelPart w hw p) (hp' : x ∈ F.modelPart w hw p') : p = p' := by
  obtain ⟨y, hy, rfl⟩ := hp
  obtain ⟨y', hy', he⟩ := hp'
  obtain rfl := (F.model w hw).inr_injective he
  exact piece_unique hw hy hy'

/-- A map of model curves is near the identity on the collars: its image of the outer core holds
what lies outside radius `11/8`, and the rim of each collar stays in that collar. -/
structure IsNearId (e : F.Carrier w' hw' ≃ₜ F.Carrier w hw) : Prop where
  outer : ∀ x : F.core,
    (∀ s : Cut F.crit C.nodes, (x : C.carrier) ∉ (F.coord (.inl s)).symm '' ball 0 (11 / 8)) →
    ∃ x' : F.core, (x' : C.carrier) ∈ F.outerCore ∧ e (F.ofCore w' hw' x') = F.ofCore w hw x
  rim : ∀ s : Cut F.crit C.nodes, ∃ x : F.core, (x : C.carrier) ∈ F.collar s ∧
    e (F.rimPoint w' hw' s) = F.ofCore w hw x

variable {F} {e : F.Carrier w' hw' ≃ₜ F.Carrier w hw}

/-- The image of a point of an inner part is in a model, within radius `11/8`. -/
theorem IsNearId.exists_of_mem_inner (he : F.IsNearId e) {p : Cut F.crit C.nodes}
    {Q : F.Carrier w' hw'} (hQ : Q ∈ F.inner w' hw' p) :
    ∃ (s : Cut F.crit C.nodes) (u : ℂ) (h : u ∈ pieceDom w (pieceSource w s)),
      pieceRadius w (pieceSource w s) u < 11 / 8 ∧ e Q = F.ofPiece w hw ⟨_, shift_add_mem h⟩ := by
  have hout : ∀ x : F.core, F.ofCore w hw x = e Q →
      ∃ s : Cut F.crit C.nodes, (x : C.carrier) ∈ (F.coord (.inl s)).symm '' ball 0 (11 / 8) := by
    intro x hx
    by_contra! h
    obtain ⟨x', hx', he'⟩ := he.outer x h
    rw [hx, e.injective.eq_iff] at he'
    exact F.ofCore_notMem_inner w' hw' hx' (he' ▸ hQ)
  rcases (F.model w hw).surjective_proj (e Q) with ⟨x | y, hP⟩
  · obtain ⟨s, z, hz, hzx⟩ := hout x hP
    rw [mem_ball_zero_iff] at hz
    have h₁ : 1 < ‖z‖ :=
      (F.symm_mem_core_iff (hz.le.trans (by norm_num))).1 (hzx ▸ x.2) rfl
    have hs : (x : C.carrier) ∈ F.collar s := hzx ▸ F.symm_mem_collar h₁ (hz.trans (by norm_num))
    refine ⟨s, toPiece w s z, toPiece_mem hw s h₁ (hz.trans (by norm_num)),
      (pieceRadius_toPiece hw s h₁).trans_lt hz, ?_⟩
    rw [← hP]
    refine (F.ofCore_eq_ofPiece w hw).2 ⟨⟨s, hs⟩, Subtype.ext ?_⟩
    rw [F.gluingMap_eq w hw hs, ← hzx, (F.coord_symm (hz.le.trans (by norm_num))).2]
  · obtain ⟨p', hp'⟩ := mem_iUnion.1 y.2
    have hself := F.pieceSource_self w ⟨_, hp'⟩
    refine ⟨p', (y : ℂ) - F.shift p', hself.symm ▸ hp', ?_, ?_⟩
    · rw [hself]
      by_contra hge
      have h₁ : 1 < pieceRadius w p' ((y : ℂ) - F.shift p') := by linarith [not_lt.1 hge]
      obtain ⟨h, heq⟩ := exists_ofCore_eq hw hp' h₁
      obtain ⟨-, -, e₃⟩ := to_fromPiece hw hp'.1 h₁
      obtain ⟨s, z, hz, hzx⟩ := hout ⟨_, h⟩ (heq.trans ((congrArg (F.ofPiece w hw)
        (Subtype.ext (add_sub_cancel _ _))).trans hP))
      rw [mem_ball_zero_iff] at hz
      obtain ⟨-, rfl⟩ := F.eq_of_symm_eq (hz.le.trans (by norm_num)) (e₃.trans_le hp'.2.le) hzx
      exact hge (e₃.symm.trans_lt hz)
    · rw [← hP]
      exact congrArg (F.ofPiece w hw) (Subtype.ext (by simp [hself]))

/-- **An inner part goes into the model of the same cut.** -/
theorem IsNearId.exists_mem_model (he : F.IsNearId e) (hsmall : ‖w'‖ < 1 / 32)
    (s : Cut F.crit C.nodes) {Q : F.Carrier w' hw'}
    (hQ : Q ∈ F.inner w' hw' (pieceSource w' s)) :
    ∃ (u : ℂ) (h : u ∈ pieceDom w (pieceSource w s)),
      pieceRadius w (pieceSource w s) u < 11 / 8 ∧ e Q = F.ofPiece w hw ⟨_, shift_add_mem h⟩ := by
  have hpart : ∀ Q' ∈ F.inner w' hw' (pieceSource w' s),
      ∃ t, e Q' ∈ F.modelPart w hw (pieceSource w t) := by
    intro Q' hQ'
    obtain ⟨t, u, h, -, hP⟩ := he.exists_of_mem_inner hQ'
    exact ⟨t, hP ▸ ⟨_, by simpa using h, rfl⟩⟩
  obtain ⟨t, u, hu, hlt, hP⟩ := he.exists_of_mem_inner hQ
  have ht : e Q ∈ F.modelPart w hw (pieceSource w t) := hP ▸ ⟨_, by simpa using hu, rfl⟩
  set A := e '' F.inner w' hw' (pieceSource w' s)
  set B := ⋃ t' ∈ {t' | pieceSource w t' ≠ pieceSource w t}, F.modelPart w hw (pieceSource w t')
  have hA : IsPreconnected A :=
    (F.isPreconnected_inner w' hw' hsmall _).image _ e.continuous.continuousOn
  have hsub : A ⊆ F.modelPart w hw (pieceSource w t) := by
    refine hA.subset_left_of_subset_union (v := B) (F.isOpen_modelPart w hw _)
      (isOpen_biUnion fun t' _ => F.isOpen_modelPart w hw _) ?_ ?_ ⟨e Q, mem_image_of_mem e hQ, ht⟩
    · refine disjoint_left.2 fun x hx hxB => ?_
      obtain ⟨t', ht', hx'⟩ := mem_iUnion₂.1 hxB
      exact ht' (F.eq_of_mem_modelPart hx' hx)
    · rintro _ ⟨Q', hQ', rfl⟩
      obtain ⟨t', ht'⟩ := hpart Q' hQ'
      by_cases h : pieceSource w t' = pieceSource w t
      · exact Or.inl (h ▸ ht')
      · exact Or.inr (mem_iUnion₂.2 ⟨t', h, ht'⟩)
  obtain ⟨x, hx, hrim⟩ := he.rim s
  have hrimS : e (F.rimPoint w' hw' s) ∈ F.modelPart w hw (pieceSource w s) :=
    ⟨F.gluingMap w hw x, (F.gluingMap_mem_edge w hw hx).1,
      hrim.symm ▸ ((F.ofCore_eq_ofPiece w hw).2 ⟨⟨s, hx⟩, rfl⟩).symm⟩
  have hcl : e (F.rimPoint w' hw' s) ∈ closure A := by
    rw [← e.image_closure]
    exact mem_image_of_mem e ((F.rimPoint_mem_closure_inner_iff w' hw' s _).2 rfl)
  obtain ⟨P', hP's, hP'A⟩ := mem_closure_iff.1 hcl _ (F.isOpen_modelPart w hw _) hrimS
  have hts : pieceSource w t = pieceSource w s := F.eq_of_mem_modelPart (hsub hP'A) hP's
  exact ⟨u, hts ▸ hu, hts ▸ hlt, hP.trans
    (congrArg (F.ofPiece w hw) (Subtype.ext (congrArg (F.shift · + u) hts)))⟩

/-- **The same nodes are smoothed.** -/
theorem IsNearId.sameNodes (he : F.IsNearId e) (hsmall : ‖w'‖ < 1 / 32)
    (hnode : ∀ k, (w'.2.1 k).2 = 0 → ∀ b, ∃ k' b', (w.2.1 k').2 = 0 ∧
      e (F.specialPoint w' hw' (.inr (k, b))) = F.specialPoint w hw (.inr (k', b'))) :
    SameNodes w' w := by
  have hmodel : ∀ s : Cut F.crit C.nodes, e (F.specialPoint w' hw' s) ∈
      F.modelPart w hw (pieceSource w s) := fun s => by
    obtain ⟨u, hu, -, hP⟩ := he.exists_mem_model hsmall s (F.specialPoint_mem_inner w' hw' s)
    exact hP ▸ ⟨_, by simpa using hu, rfl⟩
  intro k
  constructor
  · intro ht'
    obtain ⟨k', b', hk', he'⟩ := hnode k ht' true
    have hmem := hmodel (.inr (k, true))
    rw [he'] at hmem
    have h := F.eq_of_mem_modelPart hmem
      (⟨F.specialPiece w hw _, by simpa [specialPiece] using
        (specialValue_mem hw (F := F) (.inr (k', b'))).1, rfl⟩ :
        F.specialPoint w hw (.inr (k', b')) ∈ F.modelPart w hw (pieceSource w (.inr (k', b'))))
    simp only [pieceSource, hk', decide_true, Bool.and_true, Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]
    exact hk'
  · intro ht
    by_contra ht'
    have hps : pieceSource w' (.inr (k, true) : Cut F.crit C.nodes) =
        pieceSource w' (.inr (k, false)) := by simp [pieceSource, ht']
    have hQ := F.specialPoint_mem_inner w' hw' (.inr (k, false) : Cut F.crit C.nodes)
    obtain ⟨u₁, hu₁, -, hP₁⟩ := he.exists_mem_model hsmall _ hQ
    rw [← hps] at hQ
    obtain ⟨u₂, hu₂, -, hP₂⟩ := he.exists_mem_model hsmall _ hQ
    have h₁ : e (F.specialPoint w' hw' (.inr (k, false))) ∈
        F.modelPart w hw (pieceSource w (.inr (k, false))) := hP₁ ▸ ⟨_, by simpa using hu₁, rfl⟩
    have h₂ : e (F.specialPoint w' hw' (.inr (k, false))) ∈
        F.modelPart w hw (pieceSource w (.inr (k, true))) := hP₂ ▸ ⟨_, by simpa using hu₂, rfl⟩
    simpa [pieceSource, ht] using F.eq_of_mem_modelPart h₁ h₂

variable (F) {V : Type} {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}
  {pole : P → V → C.carrier}
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)}
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The critical points of the pulled back cover on the models** are the images of the critical
points of the cover, all simple. -/
theorem deriv_modelValue_iff (hF : F.Normalises f P r) (hG : F.IsCoverFamily f P r pole G O)
    {q : Param F.crit C.nodes n × V} (hq : q ∈ O) {hqw : ‖q.1‖ < 1 / 8}
    {e : F.Carrier w' hw' ≃ₜ F.Carrier q.1 hqw} (hed : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    (hed' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm)
    (hcomm : ∀ x, G q hqw (e x) = F.coverFun f r w' hw' x) {p : Cut F.crit C.nodes} {u : ℂ}
    (hu : u ∈ pieceDom q.1 p) :
    (deriv (F.modelValue G q p) u = 0 ↔ ∃ s : Cut F.crit C.nodes,
        (∀ k b, s = .inr (k, b) → (w'.2.1 k).2 ≠ 0) ∧
          e (F.specialPoint w' hw' s) = F.ofPiece q.1 hqw ⟨_, shift_add_mem hu⟩) ∧
      (deriv (F.modelValue G q p) u = 0 → deriv (deriv (F.modelValue G q p)) u ≠ 0) := by
  classical
  let _ := F.riemannSurface_carrier q.1 hqw
  let _ := F.riemannSurface_carrier w' hw'
  set y : F.pieces q.1 := ⟨_, shift_add_mem hu⟩
  set X := F.ofPiece q.1 hqw y
  set gh : ℂ → ℂ := Function.extend (Subtype.val : F.pieces q.1 → ℂ)
    (G q hqw ∘ F.ofPiece q.1 hqw) 0 with hgh
  have hfun : G q hqw ∘ F.ofPiece q.1 hqw = gh ∘ Subtype.val :=
    funext fun z => (Subtype.val_injective.extend_apply _ _ z).symm
  have hd := (F.isLocalDiffeomorph_ofCore_ofPiece q.1 hqw).2 y
  have hv : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val : F.pieces q.1 → ℂ) y :=
    Manifold.isLocalDiffeomorph_subtype_val (F.pieces q.1) y
  have hes : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω e.symm X :=
    ⟨{ toPartialEquiv := e.symm.toEquiv.toPartialEquiv
       open_source := isOpen_univ
       open_target := isOpen_univ
       contMDiffOn_toFun := contMDiffOn_omega_of_mdifferentiableOn isOpen_univ
         hed'.mdifferentiableOn
       contMDiffOn_invFun := contMDiffOn_omega_of_mdifferentiableOn isOpen_univ
         hed.mdifferentiableOn }, trivial, fun _ _ => rfl⟩
  have hGe : G q hqw = F.coverFun f r w' hw' ∘ e.symm := funext fun z => by
    rw [comp_apply, ← hcomm, e.apply_symm_apply]
  have hram : ramification gh (y : ℂ) = ramification (F.coverFun f r w' hw') (e.symm X) := by
    rw [← ramification_comp hv, ← hfun, ramification_comp hd, hGe, ramification_comp hes]
  have hord : RiemannSurface.order (fun z => gh z - gh y) (y : ℂ) =
      RiemannSurface.order (fun z => F.coverFun f r w' hw' z - F.coverFun f r w' hw' (e.symm X))
        (e.symm X) := by
    rw [← order_comp_isLocalDiffeomorphAt hes, ← order_comp_isLocalDiffeomorphAt hd,
      ← order_comp_isLocalDiffeomorphAt hv]
    refine congrArg (fun h => RiemannSurface.order h y) (funext fun z => ?_)
    simp only [comp_apply, ← hcomm, e.apply_symm_apply]
    exact (congrArg₂ (· - ·) (congrFun hfun z) (congrFun hfun y)).symm
  have hev : gh =ᶠ[𝓝 (y : ℂ)] fun z => F.modelValue G q p (z - F.shift p) := by
    have hsub : Continuous fun z : ℂ => z - F.shift p := by fun_prop
    filter_upwards [hsub.continuousAt.preimage_mem_nhds ((isOpen_pieceDom q.1 p).mem_nhds
        (show (y : ℂ) - F.shift p ∈ pieceDom q.1 p by simpa [y] using hu))] with z hz
    have hzp : z ∈ F.pieces q.1 := by simpa using shift_add_mem (F := F) hz
    rw [modelValue_eq hqw hz]
    exact (congrFun hfun ⟨z, hzp⟩).symm.trans
      (congrArg (G q hqw ∘ F.ofPiece q.1 hqw) (Subtype.ext (add_sub_cancel _ _).symm))
  have hy : (y : ℂ) - F.shift p = u := by simp [y]
  have han : AnalyticAt ℂ gh (y : ℂ) := by
    refine (AnalyticAt.fun_comp ?_
      (by fun_prop : AnalyticAt ℂ (fun z => z - F.shift p) (y : ℂ))).congr hev.symm
    rw [hy]
    exact (hG.differentiableOn_modelValue hq p).analyticAt
      ((isOpen_pieceDom q.1 p).mem_nhds hu)
  have hderiv : deriv gh (y : ℂ) = deriv (F.modelValue G q p) u := by
    rw [hev.deriv_eq, deriv_comp_sub_const, hy]
  have hderiv2 : deriv (deriv gh) (y : ℂ) = deriv (deriv (F.modelValue G q p)) u := by
    rw [hev.deriv.deriv_eq]
    simp only [funext fun z => deriv_comp_sub_const (F := ℂ) (f := F.modelValue G q p)
      (a := F.shift p) (x := z)]
    rw [deriv_comp_sub_const, hy]
  rw [← hderiv, ← hderiv2]
  have key : RiemannSurface.order
      (fun z => F.coverFun f r w' hw' z - F.coverFun f r w' hw' (e.symm X)) (e.symm X) ≠ ⊤ ∧
      (ramification (F.coverFun f r w' hw') (e.symm X) = -2 ∨
        ramification (F.coverFun f r w' hw') (e.symm X) =
          if ∃ s : Cut F.crit C.nodes, (∀ k b, s = .inr (k, b) → (w'.2.1 k).2 ≠ 0) ∧
            e (F.specialPoint w' hw' s) = X then 1 else 0) := by
    rcases (F.model w' hw').surjective_proj (e.symm X) with ⟨x | z, hX⟩
    · obtain ⟨h₁, h₂⟩ := hF.ramification_ofCore hw' x
      change F.ofCore w' hw' x = e.symm X at hX
      rw [← hX]
      refine ⟨h₁, ?_⟩
      rw [h₂]
      by_cases hxP : (x : C.carrier) ∈ P
      · exact Or.inl ((hF.ramification_core x.2).2.2 hxP)
      · refine Or.inr ?_
        rw [(hF.ramification_core x.2).2.1 hxP, if_neg]
        rintro ⟨s, -, hs⟩
        exact F.specialPoint_ne_ofCore w' hw' s x (by rw [hX, ← hs, e.symm_apply_apply])
    · obtain ⟨h₁, h₂⟩ := hF.ramification_ofPiece hw' z
      change F.ofPiece w' hw' z = e.symm X at hX
      rw [← hX]
      refine ⟨h₁, Or.inr (h₂.trans ?_)⟩
      refine if_congr (exists_congr fun s => and_congr_right fun _ => ?_) rfl rfl
      rw [← e.symm.injective.eq_iff, e.symm_apply_apply, ← hX]
      exact ⟨fun h => h ▸ rfl, fun h => ((F.model w' hw').inr_injective h).symm⟩
  obtain ⟨hne, hcases⟩ := key
  obtain ⟨hnn, hiff, hsimple⟩ := deriv_of_ramification han (hord ▸ hne)
  rw [hram] at hnn hiff hsimple
  rcases hcases with h | h
  · rw [h] at hnn
    omega
  · rw [h] at hiff hsimple
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hiff]
      split_ifs with hs
      exacts [iff_of_true one_ne_zero hs, iff_of_false (fun h => h rfl) hs]
    · have h1 := hiff.1 h0
      split_ifs at h1 hsimple with hs
      · exact hsimple rfl
      · simp at h1

end CoverDiscs

end StableMappingClass.Moduli
