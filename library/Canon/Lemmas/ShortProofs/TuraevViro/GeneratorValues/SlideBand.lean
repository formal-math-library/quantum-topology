/-
The tree values of two bands that differ by a slide differ by the associator.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideEvaluation
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideBandSide
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideSide
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideSquare
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandMovesSum

/-!
# Slides on bands

A decomposition consists of subdivided edges, and one ordinary cell lies between two of them and
a list of further edges; in a slide this is one edge, so that the cell is a triangle.  Two bands
have as spines what is left without the first side of the triangle and without its third side,
and their rims are subdivided trees that differ by the slide, below a prefix at the root.  The
tree values of the functionals that a fixed graph has on the two bands then differ by the
associator beside the colours of the prefix, up to the weights of the erased vertices.

## Main definitions

* `IsSlidePaths`: the paths and the cell between them.
* `IsPathBand`: a band whose spine leaves out one path between two cells.

## Main results

* `exists_slide_bandTreeValues`: **the tree values differ by the associator.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape
open TuraevViro.Excision (leftDualColours)

section Data

variable {D V E F : Type t} [Finite D]

open Classical in
/-- The vertices `lL`, `lQ` and `lr` of valency two subdivide edges along which `p` runs; the
paths of `lL` and of `lQ` join `L'` to `L` and `Q` to `Q'`, two vertices and two cells each, and
the cell of `L'` has the sides `L'`, those in `Ps` and `Q`. -/
structure IsSlidePaths (M : CombinatorialMapB D V E F) (p : Orientation M) (base : F → D)
    (lL lQ lr : List D) (L L' : D) (Ps : List D) (Q Q' : D) : Prop where
  valency : ∀ v ∈ lL ++ lQ ++ lr,
    M.rot (M.rot v) = v ∧ M.rot v ≠ v ∧ p.1 (M.rot v) = !p.1 v
  nodup : ((lL ++ lQ ++ lr).map M.vert).Nodup
  order : ∀ l ∈ [lL, lQ, lr], ∀ (a : List D) (v : D) (b : List D), l = a ++ v :: b →
    (∀ u ∈ lL ++ lQ ++ lr, M.flip v ≠ u ∧ M.flip v ≠ M.rot u) ∨ ∃ u ∈ a, M.flip v = M.rot u
  separate : ∀ v ∈ lQ, ∀ w ∈ lL, ∀ x ∈ [v, M.flip v, M.flip (M.rot v)], x ≠ w ∧ x ≠ M.rot w
  base_ne : ∀ f, ∀ v ∈ lL ++ lQ ++ lr, base f ≠ v ∧ base f ≠ M.rot v
  ends_ne : ∀ x ∈ [L, L', Q, Q'], ∀ v ∈ lL ++ lQ ++ lr, x ≠ v ∧ x ≠ M.rot v
  path_left : ∃ x y, (x = L' ∧ y = L ∨ x = L ∧ y = L') ∧
    ∃ n, (⇑(M.flip * M.rot))^[n] (M.flip x) = y ∧ ∀ m < n, ∃ u ∈ lL,
      (⇑(M.flip * M.rot))^[m] (M.flip x) = u ∨ (⇑(M.flip * M.rot))^[m] (M.flip x) = M.rot u
  path_right : ∃ x y, (x = Q ∧ y = Q' ∨ x = Q' ∧ y = Q) ∧
    ∃ n, (⇑(M.flip * M.rot))^[n] (M.flip x) = y ∧ ∀ m < n, ∃ u ∈ lQ,
      (⇑(M.flip * M.rot))^[m] (M.flip x) = u ∨ (⇑(M.flip * M.rot))^[m] (M.flip x) = M.rot u
  vert_ne : M.vert L' ≠ M.vert L ∧ M.vert Q ≠ M.vert Q'
  face_ne : M.face L' ≠ M.face L ∧ M.face Q ≠ M.face Q'
  cell : ((walk M L').filter fun x =>
    decide (∀ v ∈ lL ++ lQ ++ lr, x ≠ v ∧ x ≠ M.rot v)) = L' :: (Ps ++ [Q])

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t}

/-- The spine is everything off the path of `l` from `e` to `e'`, the only ordinary cells are at
these ends and each spine edge is at one; `pair` gives the other sides and the rim is one cycle
through the side of `b₀`, whose edge is no loop. -/
structure IsPathBand (S : BandShape C Rm κ) (pair : Rm → Rm) (b₀ : Rm)
    (M : CombinatorialMapB D V E F) (Y : F → Option (Center C)) (Γ : Set E) (j : Rm → D)
    (l : List D) (e e' : D) : Prop where
  mem_iff : ∀ x, M.edge x ∈ Γ ↔ (∀ v ∈ l, x ≠ v ∧ x ≠ M.rot v) ∧ x ≠ e ∧ x ≠ e'
  full : ∀ x, M.edge x ∈ Γ → Y (M.face x) = none ∨ Y (M.face (M.flip x)) = none
  cell : ∀ x, Y (M.face x) = none → M.face x = M.face e ∨ M.face x = M.face e'
  flip_pair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b)
  flip_self : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none
  root_cycle : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q'
  vert_ne : M.vert (j b₀) ≠ M.vert (M.flip (j b₀))

end Data

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o p : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Y : F → Option (Center C)} {Rm₁ κ₁ Rm₂ κ₂ : Type t} [Finite Rm₁] [Fintype κ₁] [Finite Rm₂]
  [Fintype κ₂] {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂} {Γ₁ Γ₂ : Set E}
  {j₁ : Rm₁ → D} {j₂ : Rm₂ → D} {disc₁ : κ₁ → F} {disc₂ : κ₂ → F} {pair₁ : Rm₁ → Rm₁}
  {pair₂ : Rm₂ → Rm₂} {b₁ : Rm₁} {b₂ : Rm₂} {lL lQ lr : List D} {L L' P Q Q' : D}

open Classical in
/-- **The tree values of bands that differ by a slide differ by the associator.**  The bands share
the state `x`; `lL` and `lQ` count the vertices erased beside them. -/
theorem exists_slide_bandTreeValues
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (w : k) (h₁ : IsBandIn S₁ M o base Y Γ₁ j₁ disc₁) (hs₁ : h₁.cutRim.IsCutSphere k C o base)
    (h₂ : IsBandIn S₂ M o base Y Γ₂ j₂ disc₂) (hs₂ : h₂.cutRim.IsCutSphere k C o base)
    (hM : IsSlidePaths M p base.1 lL lQ lr L L' [P] Q Q')
    (hp₁ : IsPathBand S₁ pair₁ b₁ M Y Γ₁ j₁ lL L' L)
    (hp₂ : IsPathBand S₂ pair₂ b₂ M Y Γ₂ j₂ lQ Q Q')
    {sgn₁ : Rm₁ → Bool} (hsgn₁ : ∀ b, p.1 (M.flip (j₁ b)) = sgn₁ b)
    {sgn₂ : Rm₂ → Bool} (hsgn₂ : ∀ b, p.1 (M.flip (j₂ b)) = sgn₂ b)
    {a r₀ c q : TreeShape} (hq : q.len 0 ≠ 0)
    {l₁ : List Rm₁} {σ₁ τ₁ : Rm₁ → Rm₁} {d₁ : Rm₁ → κ₁}
    (hT₁ : IsTreePathShape { S₁ with sign := sgn₁ } pair₁ l₁ b₁
      (q.append (spike (spike a r₀) c)) σ₁ τ₁ d₁)
    (hl₁ : l₁.map j₁ = lQ ++ lr) (hP : j₁ (q.last σ₁ b₁) = P)
    {l₂ : List Rm₂} {σ₂ τ₂ : Rm₂ → Rm₂} {d₂ : Rm₂ → κ₂}
    (hT₂ : IsTreePathShape { S₂ with sign := sgn₂ } pair₂ l₂ b₂
      (q.append (spike a (spike r₀ c))) σ₂ τ₂ d₂)
    (hl₂ : l₂.map j₂ = lL ++ lr) (hL : j₂ (q.last σ₂ b₂) = L)
    {x : extendedSpace k C M o base.1 (leftDualColours Y)}
    (hx : x ∈ fixedNets k M o base.1 (leftDualColours Y)) :
    let z₁ := fun b => treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))
    let z₂ := fun b => treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))
    let ρ := q.last σ₁ b₁
    let posR := σ₁ (a.last σ₁ (σ₁ (σ₁ ρ)))
    ∃ (f₁ : 𝟙_ C ⟶ ((q.append (spike (spike a r₀) c)).block σ₁ z₁ b₁).1)
      (f₂ : 𝟙_ C ⟶ ((q.append (spike a (spike r₀ c))).block σ₂ z₂ b₂).1)
      (e : q.block σ₁ z₁ b₁ ⊗ (a.block σ₁ z₁ (σ₁ (σ₁ ρ)) ⊗ (r₀.block σ₁ z₁ posR ⊗
          c.block σ₁ z₁ (σ₁ (r₀.last σ₁ posR)))) =
        q.block σ₂ z₂ b₂ ⊗ (spike a (spike r₀ c)).block σ₂ z₂ (q.last σ₂ b₂)),
      IsBandTreeValue k r w S₁ pair₁ b₁ sgn₁ l₁ (q.append (spike (spike a r₀) c))
          (fun g θ => h₁.bandNet hs₁ g θ r w x) _ f₁ ∧
        IsBandTreeValue k r w S₂ pair₂ b₂ sgn₂ l₂ (q.append (spike a (spike r₀ c)))
          (fun g θ => h₂.bandNet hs₂ g θ r w x) _ f₂ ∧
        w ^ lL.length • f₂ = w ^ lQ.length • (f₁ ≫
          ((appendIso σ₁ z₁ q (spike (spike a r₀) c) b₁).hom ≫
            q.block σ₁ z₁ b₁ ◁ (α_ _ _ _).hom ≫ eqToHom e ≫
              (appendIso σ₂ z₂ q (spike a (spike r₀ c)) b₂).inv).f) := by
  intro z₁ z₂ ρ posR
  -- first sides at the ends of the first path
  have hLY : Y (M.face L) = none ∧ Y (M.face L') = none :=
    ⟨h₁.cutRim.face_mem _ fun e => ((hp₁.mem_iff L).1 e).2.2 rfl,
      h₁.cutRim.face_mem _ fun e => ((hp₁.mem_iff L').1 e).2.1 rfl⟩
  let bs : {b : F → D // ∀ f, M.face (b f) = f} :=
    ⟨fun f => if f = M.face L' then L' else if f = M.face L then L else base.1 f, fun f => by
      dsimp only
      split_ifs with e e'
      exacts [e.symm, e'.symm, base.2 f]⟩
  have hbs : ∀ f, Y f ≠ none → base.1 f = bs.1 f := fun f hf => by
    simp only [bs]
    rw [if_neg fun e : f = M.face L' => hf (e ▸ hLY.2),
      if_neg fun e : f = M.face L => hf (e ▸ hLY.1)]
  have hbsY : ∀ f, leftDualColours Y f ≠ none → base.1 f = bs.1 f := fun f hf =>
    hbs f fun e => hf (Option.map_eq_none_iff.2 e)
  have hk : ∀ x ∈ [L, L', Q, Q'], ∀ v ∈ lL ++ lQ ++ lr, x ≠ v ∧ x ≠ M.rot v := hM.ends_ne
  have hbsk : ∀ f, ∀ v ∈ lL ++ lQ ++ lr, bs.1 f ≠ v ∧ bs.1 f ≠ M.rot v := fun f => by
    simp only [bs]
    split_ifs
    exacts [hk L' (by simp), hk L (by simp), hM.base_ne f]
  set xs := extendedRebase k o (fun f => (base.2 f).trans (bs.2 f).symm) hbsY x
  have hxs : xs ∈ fixedNets k M o bs.1 (leftDualColours Y) :=
    extendedRebase_mem_fixedNets k _ _ hx
  have h₁' := h₁.rebase hbs
  have h₂' := h₂.rebase hbs
  have hs₁' : h₁'.cutRim.IsCutSphere k C o bs := h₁.cutRim.isCutSphere_rebase hs₁
  have hs₂' : h₂'.cutRim.IsCutSphere k C o bs := h₂.cutRim.isCutSphere_rebase hs₂
  have hval₁ : ∀ g θ, h₁'.bandNet hs₁' g θ r w xs = h₁.bandNet hs₁ g θ r w x := fun g θ =>
    h₁.bandNet_rebase r hbs h₁' hs₁ hs₁' g θ w x
  have hval₂ : ∀ g θ, h₂'.bandNet hs₂' g θ r w xs = h₂.bandNet hs₂ g θ r w x := fun g θ =>
    h₂.bandNet_rebase r hbs h₂' hs₂ hs₂' g θ w x
  -- the two sides
  have hsubL : ∀ v ∈ lL, v ∈ lL ++ lQ ++ lr := fun v hv => by simp [hv]
  have hsubQ : ∀ v ∈ lQ, v ∈ lL ++ lQ ++ lr := fun v hv => by simp [hv]
  have hnd := hM.nodup
  simp only [List.map_append, List.nodup_append] at hnd
  obtain ⟨⟨hndL, hndQ, -⟩, hndr, hdisj'⟩ := hnd
  obtain ⟨⟨Da, Va, Ea, Fa, Ma, oa, ba, Za, ιa, Ta, bBa, hBa, hBYa, da, Na, NVa, NEa, NFa, N₁,
      κa, oA₁, oB₁, ca₁, cb₁, W₁, hca, hna, hWa, hfa, hfYa, Γa, ja, dca, band₁, Pa, hda, hda', -,
      -, hbBa, hja, hoA₁, hfla, hX₁⟩⟩ :=
    h₁'.exists_slideSide hdim r w hs₁' (p := p) (fun v hv => hM.valency v (hsubL v hv)) hndL
      (fun u v b e => (hM.order lL (by simp) u v b e).imp_left fun H u hu => H u (hsubL u hu))
      (fun f v hv => hbsk f v (hsubL v hv)) (fun v hv => hk L' (by simp) v (hsubL v hv))
      (fun v hv => hk L (by simp) v (hsubL v hv)) hM.path_left hM.vert_ne.1 hM.face_ne.1
      hp₁.mem_iff hp₁.full hp₁.cell hp₁.flip_pair hp₁.flip_self hp₁.root_cycle hp₁.vert_ne
  obtain ⟨⟨Db, Vb, Eb, Fb, Mb, ob, bb, Zb, ιb, Tb, bBb, hBb, hBYb, db, Nb, NVb, NEb, NFb, N₂,
      κb, oA₂, oB₂, ca₂, cb₂, W₂, hcb, hnb, hWb, hfb, hfYb, Γb, jb, dcb, band₂, Pb, hdb, hdb',
      hbBk, hoffb, -, hjb, hoA₂, hflb, hX₂⟩⟩ :=
    h₂'.exists_slideSide hdim r w hs₂' (p := p) (fun v hv => hM.valency v (hsubQ v hv)) hndQ
      (fun u v b e => (hM.order lQ (by simp) u v b e).imp_left fun H u hu => H u (hsubQ u hu))
      (fun f v hv => hbsk f v (hsubQ v hv)) (fun v hv => hk Q (by simp) v (hsubQ v hv))
      (fun v hv => hk Q' (by simp) v (hsubQ v hv)) hM.path_right hM.vert_ne.2 hM.face_ne.2
      hp₂.mem_iff hp₂.full hp₂.cell hp₂.flip_pair hp₂.flip_self hp₂.root_cycle hp₂.vert_ne
  obtain rfl : ba = bBa := hbBa ⟨by simp [bs], by simp [bs, hM.face_ne.1.symm]⟩
  -- the common decomposition
  have hka : ∀ y ∈ [ιa da, ιa (Ma.flip da)], ∀ v ∈ lL ++ lQ ++ lr, y ≠ v ∧ y ≠ M.rot v := by
    simp only [hda, hda', List.forall_mem_cons]
    exact ⟨hk L' (by simp), hk L (by simp), fun _ h => absurd h List.not_mem_nil⟩
  have hkb : ∀ y ∈ [ιb db, ιb (Mb.flip db)], ∀ v ∈ lL ++ lQ ++ lr, y ≠ v ∧ y ≠ M.rot v := by
    simp only [hdb, hdb', List.forall_mem_cons]
    exact ⟨hk Q (by simp), hk Q' (by simp), fun _ h => absurd h List.not_mem_nil⟩
  have hkB : ∀ f, ∀ v ∈ lL ++ lQ ++ lr, ιb (bBb f) ≠ v ∧ ιb (bBb f) ≠ M.rot v := fun f => by
    rcases hbBk f with e | e | ⟨g, e⟩ <;> rw [e]
    exacts [hk Q (by simp), hk Q' (by simp), hbsk g]
  have hdisj : ∀ v ∈ lr, ∀ u ∈ lL ++ lQ, v ≠ u ∧ v ≠ M.rot u := fun v hv u hu => by
    have hne : M.vert v ≠ M.vert u := fun e => hdisj' _ (by
      rw [← List.map_append]
      exact List.mem_map_of_mem hu) _ (List.mem_map_of_mem hv) e.symm
    exact ⟨fun e => hne (congrArg M.vert e),
      fun e => hne ((congrArg M.vert e).trans (M.vert_rot_eq u))⟩
  obtain ⟨⟨Dk, Vk, Ek, Fk, K, sK, g, gB, hgB, U, hgY, ν, RK, LK, QK, R₀, X₀, Y₀, J₀, K₀, s₀,
      g₀, U₀, μ₀, i₀, m₀, A₀, hc₀, hn₀, hU₀, R₂, X₂, Y₂, J₂, K₂, s₂, g₂, U₂, μ₂, i₂, m₂, A₂,
      hc₂, hn₂, hU₂, hinj, hνd, hνL, hνQ, -, hwalk, hoff, hA₀, hm₀, hμ₀, hA₂, hm₂, hμ₂, heq⟩⟩ :=
    exists_slideSquare (lr := lr) bs.2 hbsk hM.separate
      (fun v hv => hM.valency v (by simp [hv])) hndr hdisj (hM.order lr (by simp)) Pa hka hca hna
      hWa Pb hkb hBb hBYb hoffb hkB hcb hnb hWb
  rw [hda] at hνd
  rw [hda'] at hνL
  rw [hdb] at hνQ
  have hinja : Function.Injective (ιa ∘ κa) := (VertexChain.injective k Pa).comp hca.1.injective
  have hinjb : Function.Injective (ιb ∘ κb) := (VertexChain.injective k Pb).comp hcb.1.injective
  obtain ⟨c₁, hc₁, hcY₁, f₀, g₁T, φ₁, eB₁, hw₁, hcol₁, hun₁, hv₁⟩ :=
    band₁.exists_treeValue_of_chain r w (q := oA₁) (sgn := sgn₁)
      (fun b => by rw [hoA₁, hfla, hja, hsgn₁]) hT₁ hfa hfYa hA₀
      (List.map_injective_iff.2 hinja (by
        rw [hm₀, List.map_map, ← hl₁]
        exact List.map_congr_left fun b _ => (hja b).symm))
  obtain ⟨c₂, hc₂', hcY₂, f₂', g₂T, φ₂, eB₂, hw₂, hcol₂, hun₂, hv₂⟩ :=
    band₂.exists_treeValue_of_chain r w (q := oA₂) (sgn := sgn₂)
      (fun b => by rw [hoA₂, hflb, hjb, hsgn₂]) hT₂ hfb hfYb hA₂
      (List.map_injective_iff.2 hinjb (by
        rw [hm₂, List.map_map, ← hl₂]
        exact List.map_congr_left fun b _ => (hjb b).symm))
  have hf₁ : hc₀.1.faceMap (K.face (K.flip LK)) = f₀ := hun₁ _ hn₀
  have hf₂ : hc₂.1.faceMap (K.face QK) = f₂' := hun₂ _ hn₂
  set sk := ⇑(K.rot⁻¹ * K.flip)
  set s₁ := ⇑(K₀.rot⁻¹ * K₀.flip)
  set s₂' := ⇑(K₂.rot⁻¹ * K₂.flip)
  -- the triangle
  obtain ⟨PK, hΔ, hPK⟩ : ∃ PK, walk K (K.flip LK) = [K.flip LK, PK, QK] ∧ ν PK = P := by
    have hw := hwalk (K.flip LK)
    rw [hνd, hM.cell, List.singleton_append] at hw
    obtain ⟨y₀, t₀, ht₀, e₀, hr₀⟩ := List.map_eq_cons_iff.1 hw
    obtain ⟨y₁, t₁, rfl, e₁, hr₁⟩ := List.map_eq_cons_iff.1 hr₀
    obtain ⟨y₂, t₂, rfl, e₂, hr₂⟩ := List.map_eq_cons_iff.1 hr₁
    obtain rfl := List.map_eq_nil_iff.1 hr₂
    exact ⟨y₁, by rw [ht₀, hinj (e₀.trans hνd.symm), hinj (e₂.trans hνQ.symm)], e₁⟩
  -- the corners behind the prefix
  have hX : ∀ X : TreeShape, X.len 0 ≠ 0 → q.len 0 < (q.append X).len 0 := fun X h => by
    rw [len_append, q.len_eq_add (X.len 0)]
    omega
  have hj₀ : g₀ f₀ = q.last s₁ (c₁ f₀) := hc₀.1.injective <| hinj <| by
    rw [show i₀ (g₀ f₀) = (K.rot⁻¹ * K.flip) (K.flip LK) from hf₁ ▸ hc₀.new_faceMap,
      (steps_triangle hΔ).1, hPK, ← hμ₀]
    refine hP.symm.trans ?_
    have := (hw₁ _ (hX (spike (spike a r₀) c) (by simp only [len]; omega))).2
    rw [show s₁^[q.len 0] (c₁ f₀) = q.last s₁ (c₁ f₀) from q.iterate_len s₁ 0 _] at this
    rw [this, hja]
    exact congrArg j₁ (q.iterate_len σ₁ 0 b₁).symm
  have hjL : i₂ (q.last s₂' (c₂ f₂')) = LK := hinj <| by
    have := (hw₂ _ (hX (spike a (spike r₀ c)) (by simp only [len]; omega))).2
    rw [show s₂'^[q.len 0] (c₂ f₂') = q.last s₂' (c₂ f₂') from q.iterate_len s₂' 0 _] at this
    rw [← hμ₂, this, hjb, show σ₂^[q.len 0] b₂ = q.last σ₂ b₂ from q.iterate_len σ₂ 0 _, hL, hνL]
  -- the values
  obtain ⟨e, eB₁', eB₂', hev⟩ := exists_evalTree_slide (k := k) φ₁ φ₂ hc₀ hn₀ hU₀ hf₁ hc₂ hn₂
    hU₂ hf₂ hgB hgY hoff hΔ hq g₁T hc₁ hcY₁ hj₀ g₂T hc₂' hcY₂ hjL (fun m hm => (hw₁ m hm).1)
    (z₁ := z₁) hcol₁
    (fun m hm => (hw₂ m hm).1) (z₂ := z₂) hcol₂
  obtain ⟨X₁', hX₁', hX₁''⟩ := hX₁ xs hxs
  obtain ⟨X₂', hX₂', hX₂''⟩ := hX₂ xs hxs
  have hF₁ := hv₁ X₁' _ _ hX₁''
  have hF₂ := hv₂ X₂' _ _ hX₂''
  refine ⟨_, _, e, by simpa only [hX₁', hval₁] using hF₁,
    by simpa only [hX₂', hval₂] using hF₂, ?_⟩
  rw [extendedRebase_self, (heq _).1, (heq _).2, Linear.smul_comp, smul_smul, smul_smul,
    mul_comm (w ^ lQ.length)]
  exact congrArg (_ • ·) (hev _)

end ShortProofs.TuraevViroExtended
