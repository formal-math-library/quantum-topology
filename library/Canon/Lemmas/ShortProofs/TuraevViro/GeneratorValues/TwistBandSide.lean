/-
The band along one arc after the vertices and the edge of the other arc are erased.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseEdgeReorient
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainExists
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainTransfer
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorErasures
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ChainTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistBandSteps
import Canon.Lemmas.CombinatorialMap.MoveExistence

/-!
# One arc erased beside a band

When the darts off a spine are those at the vertices of valency two of one path and its two ends,
erasing these vertices and then the edge leaves a decomposition over the spine.  The functional of
a band there is that of the band left, also when the erasures are made for an orientation that runs
through the path while the band keeps its own.

## Main results

* `extendedReorient_trans_of_or`: two changes of orientation on different edges.
* `IsBandIn.exists_erasedPath`: the erasures and the band.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours base_eq_of_leftDualColours_ne_none
  leftDualColours_faceMap_face)

section Reorient

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- Two changes of orientation of which each edge meets at most one make one change. -/
theorem extendedReorient_trans_of_or {k : Type w} [Field k] [Preadditive C] [Linear k C]
    (o q p : Orientation M) (hq : ∀ x, o.1 x = q.1 x ∨ q.1 x = p.1 x) (base : F → D)
    (Z : F → Option (Center C)) (x : extendedSpace k C M o base Z) :
    extendedReorient k M q p base Z (extendedReorient k M o q base Z x) =
      extendedReorient k M o p base Z x := by
  suffices key : (extendedReorient k M q p base Z).toLinearMap ∘ₗ
      (extendedReorient k M o q base Z).toLinearMap =
        (extendedReorient k M o p base Z).toLinearMap from LinearMap.congr_fun key x
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedReorient_mk, Category.assoc,
    ← listMap_comp]
  have key : ∀ (a b c t t' t'' : Bool) (h₁ : (a == b) = t) (h₂ : (b == c) = t')
      (h₃ : (a == c) = t'') (Z : C), a = b ∨ b = c →
      ∃ e₀ : cond t' (cond t Z (Zᘁ : C)) ((cond t Z (Zᘁ : C))ᘁ : C) = cond t'' Z (Zᘁ : C),
      ∃ e : signed c (cond t' (cond t Z (Zᘁ : C)) ((cond t Z (Zᘁ : C))ᘁ : C)) =
          signed c (cond t'' Z (Zᘁ : C)),
        (reverseLeg a b t h₁ Z).hom ≫ (reverseLeg b c t' h₂ (cond t Z (Zᘁ : C))).hom ≫
          eqToHom e = (reverseLeg a c t'' h₃ Z).hom := by
    rintro a b c t t' t'' h₁ h₂ h₃ Z h₄
    cases a <;> cases b <;> cases c <;> cases t <;> cases t' <;> cases t'' <;>
      first
        | (exact absurd h₁ (by decide)) | (exact absurd h₂ (by decide))
        | (exact absurd h₃ (by decide)) | (exact absurd h₄ (by decide))
        | exact ⟨rfl, rfl, by simp [reverseLeg, signed]⟩
  have hX : reverseColour M q p (reverseColour M o q X) = reverseColour M o p X :=
    funext fun e => by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    exact (key _ _ _ _ _ _ (beq_eq_agree M o q d) (beq_eq_agree M q p d) (beq_eq_agree M o p d)
      (X (M.edge d)) (hq d)).choose
  refine extendedMk_eq_extendedMk_of_eqToHom k _ hX _ _ fun f e => ?_
  rw [Category.assoc]
  refine congrArg (ψ f ≫ ·) ?_
  obtain ⟨q', hq'⟩ := exists_listMap_eq_eqToHom
    (fun d => eqToHom (congrArg (fun W => leg M p W d) hX)) (walk M (base f)) fun d _ => ⟨_, rfl⟩
  refine (congrArg (listMap _ (walk M (base f)) ≫ ·) hq'.symm).trans ?_
  rw [← listMap_comp]
  refine congrArg (fun g => listMap g (walk M (base f))) (funext fun d => ?_)
  obtain ⟨_, _, he⟩ := key _ _ _ _ _ _ (beq_eq_agree M o q d) (beq_eq_agree M q p d)
    (beq_eq_agree M o p d) (X (M.edge d)) (hq d)
  simp only [Category.assoc]
  exact he

end Reorient

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

open Classical in
/-- **One path erased beside a band.** -/
theorem IsBandIn.exists_erasedPath
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    {D V E F Rm : Type t} [Finite D] [Finite Rm] {M : CombinatorialMapB D V E F}
    {o p : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {Y : F → Option (Center C)} {ρ : Type*} [Fintype ρ] {S : BandShape C Rm ρ} {Γ : Set E}
    {j : Rm → D} {disc : ρ → F} (h : IsBandIn S M o base Y Γ j disc)
    (hs : h.cutRim.IsCutSphere k C o base) {L : List D}
    (hv : ∀ v ∈ L, M.rot (M.rot v) = v ∧ M.rot v ≠ v ∧ p.1 (M.rot v) = !p.1 v)
    (hnd : (L.map M.vert).Nodup)
    (hord : ∀ (a : List D) (v : D) (b : List D), L = a ++ v :: b →
      (∀ u ∈ L, M.flip v ≠ u ∧ M.flip v ≠ M.rot u) ∨ ∃ u ∈ a, M.flip v = M.rot u)
    (hb : ∀ f, ∀ v ∈ L, base.1 f ≠ v ∧ base.1 f ≠ M.rot v) {e e' : D}
    (he : ∀ v ∈ L, e ≠ v ∧ e ≠ M.rot v) (he' : ∀ v ∈ L, e' ≠ v ∧ e' ≠ M.rot v)
    (hpath : ∃ x y, (x = e ∧ y = e' ∨ x = e' ∧ y = e) ∧
      ∃ n, (⇑(M.flip * M.rot))^[n] (M.flip x) = y ∧ ∀ m < n, ∃ u ∈ L,
        (⇑(M.flip * M.rot))^[m] (M.flip x) = u ∨ (⇑(M.flip * M.rot))^[m] (M.flip x) = M.rot u)
    (hvert : M.vert e ≠ M.vert e') (hface : M.face e ≠ M.face e')
    (hΓ : ∀ x, M.edge x ∈ Γ ↔ (∀ v ∈ L, x ≠ v ∧ x ≠ M.rot v) ∧ x ≠ e ∧ x ≠ e') :
    ∃ (Dp Vp Ep Fp : Type t) (_ : Finite Dp) (P : CombinatorialMapB Dp Vp Ep Fp)
      (p' : Orientation P) (c : Fp → Dp) (YP : Fp → Option (Center C)) (κ : Dp → D)
      (T : extendedSpace k C M p base.1 (leftDualColours Y) →ₗ[k]
        extendedSpace k C P p' c (leftDualColours YP))
      (bB : Fp → Dp) (hB : ∀ f, P.face (c f) = P.face (bB f))
      (hBY : ∀ f, leftDualColours YP f ≠ none → c f = bB f) (d : Dp)
      (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁) (ι : D₁ → Dp)
      (o₁ : Orientation M₁) (b₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f})
      (Y₁ : F₁ → Option (Center C)) (hc : EraseCompatible P M₁ ι d p' o₁ bB b₁.1)
      (hn : leftDualColours Y₁ (hc.1.faceMap (P.face d)) = none)
      (hZ : ∀ f, leftDualColours Y₁ (hc.1.faceMap f) = leftDualColours YP f),
      VertexChain k M p base.1 (leftDualColours Y) P p' c (leftDualColours YP) κ L T ∧
      (κ d = e ∧ κ (P.flip d) = e') ∧
      (∀ f, κ (bB f) = e ∨ κ (bB f) = e' ∨ ∃ g, κ (bB f) = base.1 g) ∧
      ι (b₁.1 (hc.1.faceMap (P.face d))) = (P.rot⁻¹ * P.flip) d ∧
      ((∀ f, Y₁ f = Y (M.face (κ (ι (b₁.1 f))))) ∧
        (∀ f, Y₁ f ≠ none → κ (ι (b₁.1 f)) = base.1 (M.face (κ (ι (b₁.1 f))))) ∧
        ∀ x y, M.face (κ (ι x)) = M.face (κ (ι y)) → M₁.face x = M₁.face y) ∧
      ((∀ x, x ∈ Set.range (κ ∘ ι) ↔ M.edge x ∈ Γ) ∧
        (∀ x, κ (ι (M₁.flip x)) = M.flip (κ (ι x))) ∧
        (∀ x, ∃ n, κ (ι (M₁.rot x)) = M.rot^[n + 1] (κ (ι x)) ∧
          ∀ m < n, M.edge (M.rot^[m + 1] (κ (ι x))) ∉ Γ) ∧
        ∀ x y, M₁.vert x = M₁.vert y ↔ M.vert (κ (ι x)) = M.vert (κ (ι y))) ∧
      ∃ (oA : Orientation M₁) (_ : ∀ x, oA.1 x = o.1 (κ (ι x))) (Γ₁ : Set E₁) (_ : ∀ a, a ∈ Γ₁)
        (j₁ : Rm → D₁) (_ : ∀ b, κ (ι (j₁ b)) = j b) (disc₁ : ρ → F₁)
        (_ : ∀ i, M.face (κ (ι (b₁.1 (disc₁ i)))) = disc i)
        (h₁ : IsBandIn S M₁ oA b₁ Y₁ Γ₁ j₁ disc₁) (hs₁ : h₁.cutRim.IsCutSphere k C oA b₁),
        ∀ (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q)
          (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)
          (r : {r : TensorCat.SimpleClass C → k //
            ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
          (w : k) (x : extendedSpace k C M o base.1 (leftDualColours Y)),
          h.bandNet hs g θ r w x = w ^ L.length * h₁.bandNet hs₁ g θ r w
            (extendedReorient k M₁ o₁ oA b₁.1 (leftDualColours Y₁) (extendedEraseEdgeNet k hc hn
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hZ f)))
                (extendedRebase k p' hB hBY
                  (T (extendedReorient k M o p base.1 (leftDualColours Y) x)))))) := by
  obtain ⟨Dp, Vp, Ep, Fp, _, P, p', c, W, κ, T, hP⟩ := exists_vertexChain k M p base.1 base.2
    (leftDualColours Y) L hv hnd hb hord
  have hc' : ∀ f, P.face (c f) = f := hP.face_base' k base.2
  let YP : Fp → Option (Center C) := fun f => Y (M.face (κ (c f)))
  obtain rfl : W = leftDualColours YP := funext fun f => (hP.colour_eq k base.2 f).symm
  -- the two ends of the path
  obtain ⟨d, hd⟩ := (hP.mem_range_iff k e).2 he
  obtain ⟨d', hd'⟩ := (hP.mem_range_iff k e').2 he'
  have hdd : P.flip d = d' := by
    obtain ⟨x, y, hxy, n, hn, hm⟩ := hpath
    have hflip : ∀ a b, κ a = x → κ b = y → P.flip a = b := fun a b ha hb =>
      hP.flip_eq_of_path (n := n) (by rw [ha, hb, hn]) fun m hlt hz => by
        rw [ha] at hz
        obtain ⟨u, hu, hzu⟩ := hm m hlt
        obtain ⟨h₁, h₂⟩ := (hP.mem_range_iff k _).1 hz u hu
        exact hzu.elim h₁ h₂
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hflip d d' hd hd'
    · rw [← hflip d' d hd' hd, P.flip_flip]
  subst hdd
  have heΓ : M.edge e ∉ Γ := fun hx => ((hΓ e).1 hx).2.1 rfl
  have heΓ' : M.edge e' ∉ Γ := fun hx => ((hΓ e').1 hx).2.2 rfl
  have hYd : ∀ x : Dp, M.edge (κ x) ∉ Γ → YP (P.face x) = none := fun x hx => by
    show Y _ = none
    rw [(hP.face_eq_iff k _ _).1 (hc' (P.face x))]
    exact h.cutRim.face_mem _ hx
  have hvd : P.vert d ≠ P.vert (P.flip d) := fun hh => hvert (by
    have := (hP.vert_eq_iff k _ _).1 hh
    rwa [hd, hd'] at this)
  have hfd : P.face d ≠ P.face (P.flip d) := fun hh => hface (by
    have := (hP.face_eq_iff k _ _).1 hh
    rwa [hd, hd'] at this)
  -- the first sides above the erasure
  let bB : Fp → Dp :=
    Function.update (Function.update c (P.face d) d) (P.face (P.flip d)) (P.flip d)
  have hbBd : bB (P.face d) = d := by simp [bB, hfd]
  have hbBd' : bB (P.face (P.flip d)) = P.flip d := by simp [bB]
  have hbBo : ∀ f, f ≠ P.face d → f ≠ P.face (P.flip d) → bB f = c f := fun f h₁ h₂ => by
    simp [bB, h₁, h₂]
  have hbBf : ∀ f, P.face (bB f) = f := fun f => by
    by_cases h₂ : f = P.face (P.flip d)
    · rw [h₂, hbBd']
    · by_cases h₁ : f = P.face d
      · rw [h₁, hbBd]
      · rw [hbBo f h₁ h₂, hc']
  have hdY : YP (P.face d) = none := hYd d (by rwa [hd])
  have hdY' : YP (P.face (P.flip d)) = none := hYd _ (by rwa [hd'])
  have hbB : ∀ f, YP f ≠ none → c f = bB f := fun f hf =>
    (hbBo f (fun e => hf (e ▸ hdY)) fun e => hf (e ▸ hdY')).symm
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, ι, hE⟩ := P.exists_isEdgeErasure hvd hfd
  obtain ⟨b₁, hc⟩ := exists_eraseCompatible hE p' hbBf hbBd hbBd'
  have hb₁ : ∀ f, M₁.face (b₁ f) = f := hc.2.2.2.2.1
  let Y₁ : F₁ → Option (Center C) := fun f => Y (M.face (κ (ι (b₁ f))))
  have hY₁ : ∀ f, Y₁ f = YP (P.face (ι (b₁ f))) := fun f =>
    congrArg Y ((hP.face_eq_iff k _ _).1 (hc' _)).symm
  have hcast : YP = fun f => Y₁ (hc.1.faceMap f) := funext fun f => by
    rw [hY₁]
    rcases (hc.1.faceMap_eq_iff _ _).1 (hc.faceMap_face_base' (hc.1.faceMap f)) with
      e₁ | ⟨h₁, h₂⟩
    · rw [e₁]
    · rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      (rw [h₁, h₂] <;> simp only [hdY, hdY'])
  have hn : leftDualColours Y₁ (hc.1.faceMap (P.face d)) = none :=
    leftDualColours_faceMap_face hc Y₁ ((congrFun hcast _).symm.trans hdY)
  have hZ : ∀ f, leftDualColours Y₁ (hc.1.faceMap f) = leftDualColours YP f := fun f =>
    (congrFun (congrArg leftDualColours hcast) f).symm
  -- where the darts left lie
  have hrange : ∀ x, x ∈ Set.range (κ ∘ ι) ↔ M.edge x ∈ Γ := fun x => by
    rw [hΓ, Set.range_comp, ← hP.mem_range_iff k x, hc.1.range_eq,
      Set.image_compl_eq_range_sdiff_image
      (hP.injective k), Set.image_pair, hd, hd']
    simp
  have hflip : ∀ x, κ (ι (M₁.flip x)) = M.flip (κ (ι x)) := fun x => by
    rw [hc.1.flip_apply]
    refine hP.flip_apply_of_mem k ?_
    have hx : M.edge (M.flip (κ (ι x))) ∈ Γ := by
      rw [M.edge_flip_eq]
      exact (hrange _).1 ⟨x, rfl⟩
    exact (hP.mem_range_iff k _).2 ((hΓ _).1 hx).1
  let oA : Orientation M₁ := ⟨fun x => o.1 (κ (ι x)), fun x => by
    show o.1 (κ (ι (M₁.flip x))) = _
    rw [hflip, o.2]⟩
  let oQ : Orientation M := ⟨fun x => if M.edge x ∈ Γ then o.1 x else p.1 x, fun x => by
    simp only [M.edge_flip_eq]
    split_ifs
    exacts [o.2 x, p.2 x]⟩
  have hoQ : ∀ x, M.edge x ∈ Γ → o.1 x = oQ.1 x := fun x hx => by simp [oQ, hx]
  have hoP : ∀ x, o.1 x = oQ.1 x ∨ oQ.1 x = p.1 x := fun x => by
    by_cases hx : M.edge x ∈ Γ
    · exact Or.inl (hoQ x hx)
    · exact Or.inr (if_neg hx)
  have hLΓ : ∀ v ∈ L, M.edge v ∉ Γ ∧ M.edge (M.rot v) ∉ Γ := fun v hv' =>
    ⟨fun hx => (((hΓ v).1 hx).1 v hv').1 rfl, fun hx => (((hΓ _).1 hx).1 v hv').2 rfl⟩
  obtain ⟨q', T', hQ, hT'⟩ := hP.exists_reorient (p := oQ) fun v hv' =>
    ⟨if_neg (hLΓ v hv').1, if_neg (hLΓ v hv').2⟩
  -- the band through the moves
  have h₀ := h.reorient hoQ
  have hs₀ : h₀.cutRim.IsCutSphere k C oQ base := h.cutRim.isCutSphere_reorient hs
  obtain ⟨Γ', j', disc', h', hs', hm, hj, hdisc, hval⟩ :=
    hQ.exists_bandNet hdim base.2 hc' rfl rfl (fun _ => rfl) h₀ hs₀ hLΓ
  have h'' := h'.rebase (base₂ := ⟨bB, hbBf⟩) hbB
  have hs'' : h''.cutRim.IsCutSphere k C q' ⟨bB, hbBf⟩ := h'.cutRim.isCutSphere_rebase hs'
  have hcQ : EraseCompatible P M₁ ι d q' oA bB b₁ := ⟨hc.1, fun x => by
    show o.1 (κ (ι x)) = q'.1 (ι x)
    rw [hQ.orientation_eq k]
    exact hoQ _ ((hrange _).1 ⟨x, rfl⟩), hc.2.2⟩
  have hdΓ' : P.edge d ∉ Γ' := fun hx => heΓ (hd ▸ (hm d).1 hx)
  let Γ₁ : Set E₁ := {a | hc.1.edgeMap a ∈ Γ'}
  have hΓ₁ : ∀ a, a ∈ Γ₁ := fun a => by
    obtain ⟨x, rfl⟩ := M₁.edge_surjective a
    show hc.1.edgeMap (M₁.edge x) ∈ Γ'
    rw [hc.1.edgeMap_edge, hm]
    exact (hrange _).1 ⟨x, rfl⟩
  have hY₁d : Y₁ (hc.1.faceMap (P.face d)) = none := (congrFun hcast _).symm.trans hdY
  have key : ∀ (Y₂ : Fp → Option (Center C)) (e₂ : Y₂ = fun f => Y₁ (hc.1.faceMap f))
      (hb₂ : IsBandIn S P q' ⟨bB, hbBf⟩ Y₂ Γ' j' disc')
      (hsb : hb₂.cutRim.IsCutSphere k C q' ⟨bB, hbBf⟩),
      ∃ (j₁ : Rm → D₁) (h₁ : IsBandIn S M₁ oA ⟨b₁, hb₁⟩ Y₁ Γ₁ j₁
          fun i => hc.1.faceMap (disc' i))
        (hs₁ : h₁.cutRim.IsCutSphere k C oA ⟨b₁, hb₁⟩), (∀ b, ι (j₁ b) = j' b) ∧
        ∀ g θ r w (x : extendedSpace k C P q' bB (leftDualColours Y₂)),
          h₁.bandNet hs₁ g θ r w (extendedEraseEdgeNet k hcQ
            (leftDualColours_faceMap_face hcQ Y₁ hY₁d)
            (extendedPrecomp (fun f => eqToHom (congrArg discSource
              (congrArg (fun Z => leftDualColours Z f) e₂).symm)) x)) =
            hb₂.bandNet hsb g θ r w x := by
    rintro Y₂ rfl hb₂ hsb
    obtain ⟨j₁, hj₁, h₁⟩ := IsBandIn.exists_erase (base' := ⟨b₁, hb₁⟩) (Y := Y₁) hcQ hY₁d hb₂
      hdΓ' (Γ' := Γ₁) fun _ => Iff.rfl
    have hs₁ : h₁.cutRim.IsCutSphere k C oA ⟨b₁, hb₁⟩ :=
      (hb₂.cutRim.isCutSphere_erase_iff h₁.cutRim hcQ
        (IsBandIn.keepsSpine (base := ⟨bB, hbBf⟩) (base' := ⟨b₁, hb₁⟩) (Y := Y₁) hcQ hY₁d hdΓ'
          fun _ => Iff.rfl) hj₁).1 hsb
    exact ⟨j₁, h₁, hs₁, hj₁, fun g θ r w x =>
      hb₂.bandNet_eraseEdge hcQ hY₁d rfl h₁ hdΓ' (fun _ => Iff.rfl) hj₁ hsb hs₁ g θ r w x⟩
  obtain ⟨j₁, h₁, hs₁, hj₁, hv₁⟩ := key YP hcast h'' hs''
  have hcell : ∀ f, Y₁ f ≠ none → κ (ι (b₁ f)) = base.1 (M.face (κ (ι (b₁ f)))) := fun f hf => by
    rw [hY₁] at hf
    have hne : ι (b₁ f) ≠ (P.rot⁻¹ * P.flip) d := fun e₁ => hf (by
      rw [e₁, face_next]
      exact hdY)
    have e₁ := (hc.2.2.2.2.2 f).resolve_left hne
    rw [← hbB _ hf] at e₁
    have e₂ := hP.base_eq k base.2 (P.face (ι (b₁ f)))
    rw [e₁] at e₂
    exact e₂.symm
  have hface₁ : ∀ x y, M.face (κ (ι x)) = M.face (κ (ι y)) → M₁.face x = M₁.face y :=
    fun x y hxy => by
      rw [← hc.1.faceMap_face, ← hc.1.faceMap_face, (hP.face_eq_iff k _ _).2 hxy]
  have hnew : ι (b₁ (hc.1.faceMap (P.face d))) = (P.rot⁻¹ * P.flip) d := by
    rcases hc.2.2.2.2.2 (hc.1.faceMap (P.face d)) with e₁ | e₁
    · exact e₁
    · rcases (hc.1.faceMap_eq_iff _ _).1 (hc.faceMap_face_base' (hc.1.faceMap (P.face d))) with
        e₂ | ⟨e₂ | e₂, -⟩
      all_goals rw [e₂] at e₁
      · exact absurd ⟨_, (hbBd.symm.trans e₁).symm⟩ (by simp [hc.1.range_eq] : d ∉ Set.range ι)
      · exact absurd ⟨_, (hbBd.symm.trans e₁).symm⟩ (by simp [hc.1.range_eq] : d ∉ Set.range ι)
      · exact absurd ⟨_, (hbBd'.symm.trans e₁).symm⟩
          (by simp [hc.1.range_eq] : P.flip d ∉ Set.range ι)
  refine ⟨Dp, Vp, Ep, Fp, ‹_›, P, p', c, YP, κ, T, bB, fun f => (hc' f).trans (hbBf f).symm,
    base_eq_of_leftDualColours_ne_none (M := P) (base := ⟨c, hc'⟩) (base' := ⟨bB, hbBf⟩) YP hbB, d,
    D₁, V₁, E₁, F₁, ‹_›, M₁, ι, restrictOrientation hE p', ⟨b₁, hb₁⟩, Y₁, hc, hn, hZ, hP,
    ⟨hd, hd'⟩, fun f => ?_, hnew, ⟨fun _ => rfl, hcell, hface₁⟩,
    ⟨hrange, hflip, fun x => hP.exists_first_return hc.1 (hd.symm ▸ heΓ) (hd'.symm ▸ heΓ') x,
      fun x y => (hc.1.vert_eq_iff _ _).trans (hP.vert_eq_iff k _ _)⟩,
    oA, fun _ => rfl, Γ₁, hΓ₁, j₁, fun b => by rw [hj₁, hj], fun i => hc.1.faceMap (disc' i),
    fun i => ?_, h₁, hs₁, fun g θ r w x => ?_⟩
  · by_cases e₂ : f = P.face (P.flip d)
    · exact Or.inr (Or.inl (by rw [e₂, hbBd', hd']))
    · by_cases e₁ : f = P.face d
      · exact Or.inl (by rw [e₁, hbBd, hd])
      · exact Or.inr (Or.inr ⟨M.face (κ (c f)), by rw [hbBo f e₁ e₂, hP.base_eq k base.2]⟩)
  · have hf : Y₁ (hc.1.faceMap (disc' i)) ≠ none := by
      rw [h₁.colour_eq i]
      exact Option.some_ne_none _
    rw [← hdisc i]
    have e₁ := hc.faceMap_face_base' (hc.1.faceMap (disc' i))
    have hoff : YP (disc' i) ≠ none := by
      rw [congrFun hcast]
      exact hf
    have e₂ : P.face (ι (b₁ (hc.1.faceMap (disc' i)))) = disc' i :=
      ((hc.1.faceMap_eq_iff _ _).1 e₁).resolve_right fun hh =>
        hh.2.elim (fun e => hoff (e ▸ hdY)) fun e => hoff (e ▸ hdY')
    exact (hP.face_eq_iff k _ _).1 (e₂.trans (hc' _).symm)
  · have hz : extendedReorient k M o p base.1 (leftDualColours Y) x =
        extendedReorient k M oQ p base.1 (leftDualColours Y)
          (extendedReorient k M o oQ base.1 (leftDualColours Y) x) :=
      (extendedReorient_trans_of_or o oQ p hoP base.1 _ x).symm
    rw [← h.bandNet_reorient r h₀ hoQ hs hs₀ g θ x]
    refine (hval g θ r w _).trans (congrArg (_ * ·) ?_)
    refine (h'.bandNet_rebase r hbB h'' hs' hs'' g θ w _).symm.trans ?_
    refine (hv₁ g θ r w _).symm.trans (congrArg (h₁.bandNet hs₁ g θ r w) ?_)
    rw [extendedReorient_extendedEraseEdgeNet hc hcQ hn k]
    refine congrArg (extendedEraseEdgeNet k hcQ _) ?_
    refine Eq.trans ?_ (LinearMap.congr_fun
      (extendedReorient_comp_extendedPrecomp k
        fun f => eqToHom (congrArg discSource (hZ f))) _).symm
    refine congrArg (extendedPrecomp _) ?_
    refine Eq.trans ?_ (extendedReorient_extendedRebase _ _ _).symm
    refine congrArg (extendedRebase k q' _ _) (Eq.trans ?_ (hT' _).symm)
    refine congrArg T' ?_
    rw [hz]
    exact ((extendedReorient k M oQ p base.1 (leftDualColours Y)).symm_apply_apply _).symm

end ShortProofs.TuraevViroExtended
