/-
The tree value of a band beside two loops, read after the chain of its tree.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainBands
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainBase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainRebase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainTransfer
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.LoopsMerged
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeReorient
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistBandSide

/-!
# Tree values beside two loops

A band leaves out two circles, which a chain of erasures has shortened to loops between three
2-cells.  When a second chain erases the vertices listed for the shape of the band, the tree value
of the functionals of a fixed graph is the evaluation of what the two chains give, merged along
the two loops and multiplied by the weights of the vertices of the first chain.

## Main results

* `IsBandIn.exists_bandTreeValue_mergedTwice`: **the tree value.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours base_eq_of_leftDualColours_ne_none)

section First

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M}
  {o' : Orientation M'} {base : F → D} {base' : F' → D'} {Z : F → Option (Center C)}
  {Z' : F' → Option (Center C)} {ι : D' → D} {l : List D}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}

/-- A merge keeps flips. -/
theorem IsMergeAlong.flip_apply [MonoidalPreadditive C] [PivotalCategoryB C] {d : D}
    {L : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
    (hL : IsMergeAlong k M o base Z M' o' base' Z' ι d L) (x : D') :
    ι (M'.flip x) = M.flip (ι x) := by
  obtain ⟨-, -, -, -, -, _, _, _, _, hM, -⟩ := hL
  exact hM.flip_apply x

/-- The orientation read through a merge. -/
theorem IsMergeAlong.exists_orientation [MonoidalPreadditive C] [PivotalCategoryB C] {d : D}
    {L : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
    (hL : IsMergeAlong k M o base Z M' o' base' Z' ι d L) (p : Orientation M) :
    ∃ p' : Orientation M', ∀ x, p'.1 x = p.1 (ι x) :=
  ⟨⟨fun x => p.1 (ι x), fun x => (congrArg p.1 (hL.flip_apply x)).trans (p.2 _)⟩, fun _ => rfl⟩

end First

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D₀ V₀ E₀ F₀ Dn Vn En Fn : Type t} [Finite D] [Finite D₀] [Finite Dn]
  {M : CombinatorialMapB D V E F} {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {N : CombinatorialMapB Dn Vn En Fn} {o p : Orientation M} {p₀ : Orientation M₀}
  {pn : Orientation N} {base : {b : F → D // ∀ f, M.face (b f) = f}} {base₀ : F₀ → D₀}
  {bn : Fn → Dn} {Y : F → Option (Center C)} {Z₀ : F₀ → Option (Center C)}
  {Zn : Fn → Option (Center C)} {κ₀ : D₀ → D} {κn : Dn → D₀} {m : List D} {ln : List D₀}
  {A₀ : extendedSpace k C M p base.1 (leftDualColours Y) →ₗ[k] extendedSpace k C M₀ p₀ base₀ Z₀}
  {A : extendedSpace k C M₀ p₀ base₀ Z₀ →ₗ[k] extendedSpace k C N pn bn Zn}
  {Rm Kc : Type t} [Finite Rm] [Fintype Kc] {S : BandShape C Rm Kc} {Γ : Set E} {j : Rm → D}
  {disc : Kc → F} {pair : Rm → Rm} {b₀ : Rm} {sgn : Rm → Bool} {l : List Rm}

open Classical in
/-- **The tree value beside two loops.**  The vertices at `m` lie on the two circles; the loops at
`e₁` and `e₂` are what is left of them after both chains. -/
theorem IsBandIn.exists_bandTreeValue_mergedTwice
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {w : k} (hw : w ≠ 0) (h : IsBandIn S M o base Y Γ j disc)
    (hs : h.cutRim.IsCutSphere k C o base) (hp : ∀ b, p.1 (M.flip (j b)) = sgn b)
    (P : VertexChain k M p base.1 (leftDualColours Y) M₀ p₀ base₀ Z₀ κ₀ m A₀)
    (hm : ∀ v ∈ m, M.edge v ∉ Γ ∧ M.edge (M.rot v) ∉ Γ)
    (Q : VertexChain k M₀ p₀ base₀ Z₀ N pn bn Zn κn ln A) (hl : ln.map κ₀ = l.map j)
    {e₁ e₂ y₀ : Dn} (hfl₁ : κn (N.flip e₁) = M₀.flip (κn e₁))
    (hfl₂ : κn (N.flip e₂) = M₀.flip (κn e₂)) (hy₀ : κ₀ (κn y₀) = j b₀)
    (hloop₁ : M₀.vert (M₀.flip (κn e₁)) = M₀.vert (κn e₁))
    (hloop₂ : M₀.vert (M₀.flip (κn e₂)) = M₀.vert (κn e₂))
    (hvert : M₀.vert (κn e₂) ≠ M₀.vert (κn e₁)) (hne₁ : N.face e₁ ≠ N.face (N.flip e₁))
    (hface : N.face e₂ = N.face (N.flip e₁)) (hne₂ : N.face (N.flip e₂) ≠ N.face e₁)
    (hne₃ : N.face (N.flip e₂) ≠ N.face (N.flip e₁))
    (hY₁ : Zn (N.face e₁) = none) (hY₂ : Zn (N.face (N.flip e₁)) = none)
    (hY₃ : Zn (N.face (N.flip e₂)) = none) (hb₁ : bn (N.face e₁) = e₁)
    (hb₂ : bn (N.face (N.flip e₁)) = N.flip e₁) (hb₃ : bn (N.face (N.flip e₂)) = N.flip e₂)
    (hΓ : ∀ x, M.edge (κ₀ x) ∈ Γ ↔
      x ∉ ({κn e₁, M₀.flip (κn e₁), κn e₂, M₀.flip (κn e₂)} : Set D₀))
    (hcell : ∀ x, Zn (N.face x) = none → N.face x = N.face e₁ ∨
      N.face x = N.face (N.flip e₁) ∨ N.face x = N.face (N.flip e₂))
    (hfull : ∀ x, M.edge x ∈ Γ → Y (M.face x) = none ∨ Y (M.face (M.flip x)) = none)
    (hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none)
    (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
    (hv₀ : M.vert (j b₀) ≠ M.vert (M.flip (j b₀))) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (N₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
      (p₁ : Orientation N₁) (b₁ c₁ : F₁ → D₁) (Z₁ : F₁ → Option (Center C))
      (hc₁ : ∀ f, N₁.face (b₁ f) = N₁.face (c₁ f)) (hc₁Y : ∀ f, Z₁ f ≠ none → b₁ f = c₁ f)
      (ι₁ : D₁ → Dn)
      (L₁ : extendedSpace k C N pn bn Zn →ₗ[k] extendedSpace k C N₁ p₁ b₁ Z₁) (e' : D₁)
      (D₂ V₂ E₂ F₂ : Type t) (_ : Finite D₂) (N₂ : CombinatorialMapB D₂ V₂ E₂ F₂)
      (p₂ : Orientation N₂) (b₂ c₂ : F₂ → D₂) (Z₂ : F₂ → Option (Center C))
      (hc₂ : ∀ f, N₂.face (b₂ f) = N₂.face (c₂ f)) (hc₂Y : ∀ f, Z₂ f ≠ none → b₂ f = c₂ f)
      (ι₂ : D₂ → D₁)
      (L₂ : extendedSpace k C N₁ p₁ c₁ Z₁ →ₗ[k] extendedSpace k C N₂ p₂ b₂ Z₂) (y : D₂),
      IsMergeAlong k N pn bn Zn N₁ p₁ b₁ Z₁ ι₁ e₁ L₁ ∧
        IsMergeAlong k N₁ p₁ c₁ Z₁ N₂ p₂ b₂ Z₂ ι₂ e' L₂ ∧
        ι₁ e' = e₂ ∧ (∀ f, f ≠ N₁.face e' → c₁ f = b₁ f) ∧
        ι₁ (ι₂ y) = y₀ ∧ c₂ (N₂.face y) = y ∧ (∀ f, f ≠ N₂.face y → c₂ f = b₂ f) ∧
        ∀ {T : TreeShape} {σ pp : Rm → Rm} {dd : Rm → Kc},
          IsTreePathShape { S with sign := sgn } pair l b₀ T σ pp dd →
          ∃ (hT : IsTreeSphere N₂ c₂ Z₂ (N₂.face y) T),
            treeObject N₂ c₂ Z₂ (N₂.face y) T = (T.block σ
              (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (dd b))) b₀ :
                DrinfeldCenter C) ∧
            ∀ z ∈ fixedNets k M o base.1 (leftDualColours Y),
              ∀ (B : Center C) (e : treeBlock N₂ c₂ Z₂ (N₂.face y) T = B),
                IsBandTreeValue k r w S pair b₀ sgn l T (fun g θ => h.bandNet hs g θ r w z) B
                  (evalTree k p₂ hT (w ^ m.length • extendedRebase k p₂ hc₂ hc₂Y
                    (L₂ (extendedRebase k p₁ hc₁ hc₁Y (L₁
                      (A (A₀ (extendedReorient k M o p base.1 (leftDualColours Y) z))))))) ≫
                    eqToHom (congrArg (·.1) e)) := by
  -- an orientation that agrees with `o` on the spine and with `p` off it
  let q : Orientation M := ⟨fun x => if M.edge x ∈ Γ then o.1 x else p.1 x, fun x => by
    simp only [M.edge_flip_eq]
    split_ifs
    exacts [o.2 x, p.2 x]⟩
  obtain ⟨q₀, T', P', hT'⟩ := P.exists_reorient (p := q) fun v hv => by
    simp [q, (hm v hv).1, (hm v hv).2]
  obtain ⟨hb₀, Y₀, rfl, Γ₀, L, PL, hL⟩ := P'.exists_bandMoves base.2 Y rfl Γ hm
  have hQb : ∀ f, N.face (bn f) = f := Q.face_base' k hb₀
  have hfacen := Q.face_eq_iff k
  have hcoln : ∀ x, Zn (N.face x) = none ↔ Y₀ (M₀.face (κn x)) = none := fun x => by
    rw [← Q.colour_eq k hb₀, (hfacen _ _).1 (hQb (N.face x))]
    exact Option.map_eq_none_iff
  have hcol₀ : ∀ x, Y₀ (M₀.face x) = none ↔ Y (M.face (κ₀ x)) = none := fun x => by
    rw [← Option.map_eq_none_iff, ← Option.map_eq_none_iff (x := Y (M.face (κ₀ x)))]
    refine Iff.of_eq (congrArg (· = none) ?_)
    show leftDualColours Y₀ (M₀.face x) = leftDualColours Y (M.face (κ₀ x))
    rw [← P.colour_eq k base.2, (P.face_eq_iff k _ _).1 (P.face_base' k base.2 (M₀.face x))]
  have hsurj : ∀ x, ∃ u, M₀.face (κn u) = M₀.face x := fun x => by
    obtain ⟨u, hu⟩ := Q.base_mem_range hb₀ (M₀.face x)
    exact ⟨u, by rw [hu, hb₀]⟩
  have hκfl : ∀ x, M.edge (κ₀ x) ∈ Γ → κ₀ (M₀.flip x) = M.flip (κ₀ x) := fun x hx =>
    P.flip_apply fun v hv => ⟨fun e => (hm v hv).1 (e ▸ hx), fun e => (hm v hv).2 (e ▸ hx)⟩
  -- the band below the first chain
  have ho : ∀ x, M.edge x ∈ Γ → o.1 x = q.1 x := fun x hx => by simp [q, hx]
  obtain ⟨Γ', j₀, disc₀, h₀, hs₀, hΓ', hj₀, -, hv⟩ :=
    ((BandMoves.reorient (k := k) base Y ho).trans PL).exists_band hdim h subset_rfl hs
  have hjflip : ∀ b, κ₀ (M₀.flip (j₀ b)) = M.flip (j b) := fun b => by
    rw [hκfl (j₀ b) ((hΓ' _).1 (h₀.cutRim.edge_rim b))]
    exact congrArg M.flip (hj₀ b)
  have hb₀' : ∀ u, bn (N.face u) = u → base₀ (M₀.face (κn u)) = κn u := fun u hu => by
    rw [← (hfacen _ _).1 (hQb (N.face u)), Q.base_eq k hb₀, hu]
  have hfn₁ : M₀.face (κn (N.flip e₁)) = M₀.face (M₀.flip (κn e₁)) := by rw [hfl₁]
  have hfn₂ : M₀.face (κn (N.flip e₂)) = M₀.face (M₀.flip (κn e₂)) := by rw [hfl₂]
  have hne₃' : M₀.face (M₀.flip (κn e₂)) ≠ M₀.face (M₀.flip (κn e₁)) := by
    rwa [Ne, ← hfn₁, ← hfn₂, ← hfacen]
  have hne₂' : M₀.face (M₀.flip (κn e₂)) ≠ M₀.face (κn e₁) := by
    rwa [Ne, ← hfn₂, ← hfacen]
  obtain ⟨Da, Va, Ea, Fa, _, Ma, oa, ba, ca, Ya, hcaY, ιa, La, d', Db, Vb, Eb, Fb, _, Mb, ob, bb,
      cb, Yb, hcbY, ιb, Lb, Γb, jb, discb, hB, hLa, hLb, hd', hloop', hne', hca, hcb, hjb, hval⟩ :=
    h₀.exists_mergedBand (pair := pair) (b₀ := b₀) hdim r hw hs₀ hloop₁ hloop₂ hvert
      (by rwa [Ne, ← hfn₁, ← hfacen]) (by rwa [← hfn₁, ← hfacen]) hne₂' hne₃'
      ((hcoln _).1 hY₁) (hfn₁ ▸ (hcoln _).1 hY₂) (hfn₂ ▸ (hcoln _).1 hY₃)
      (hb₀' _ hb₁) (by rw [← hfl₁]; exact hb₀' _ hb₂) (by rw [← hfl₂]; exact hb₀' _ hb₃)
      (fun x => (hΓ' x).trans (hΓ x))
      (fun x hx => by
        obtain ⟨u, hu⟩ := hsurj x
        rw [← hu, ← hfn₁, ← hfn₂, ← hfacen, ← hfacen, ← hfacen]
        exact hcell u ((hcoln u).2 (by rw [hu]; exact hx)))
      (fun x hx => by
        have hx' := (hΓ' x).1 hx
        rcases hfull _ hx' with e | e
        · exact Or.inl ((hcol₀ _).2 e)
        · exact Or.inr ((hcol₀ _).2 (by rw [hκfl x hx']; exact e)))
      (fun b hb => P.injective k (by
        rw [hjflip, hpair b hb]
        exact (hj₀ _).symm))
      (fun b hb e => hpair' b hb (hjflip b ▸ (hcol₀ _).1 e)) hroot
      (fun e => hv₀ (by
        have := (P.vert_eq_iff k _ _).1 e
        rw [hjflip] at this
        exact (congrArg M.vert (hj₀ b₀).symm).trans this))
  obtain ⟨pa, hpa⟩ := hLa.exists_orientation p₀
  obtain ⟨pb, hpb⟩ := hLb.exists_orientation pa
  have hLa' := hLa.reorient k p₀ pa hpa
  have hLb' := hLb.reorient k pa pb hpb
  -- the second chain through the merges
  set z₁ := (N.rot⁻¹ * N.flip) (N.flip e₁)
  have hz₁f : M₀.face (κn z₁) = M₀.face (M₀.flip (κn e₁)) := by
    rw [← hfn₁, ← hfacen]
    exact ((N.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _))).symm
  have hz₁v : M₀.vert (κn z₁) = M₀.vert (κn e₁) :=
    (Q.vert_eq_iff k _ _).1 ((vert_faceStep _).trans (by rw [N.flip_flip]))
  obtain ⟨D₁, V₁, E₁, F₁, _, N₁, p₁, b₁, Z₁, κ₁, ι₁, e₁', l₁, A₁, L₁, Q₁, hL₁, he₁', hsq₁, hl₁,
      heq₁⟩ := Q.exists_mergeSquare hdim hb₀ ⟨Y₀, rfl⟩ hLa' hloop₁
    (by rwa [Ne, ← hfn₁, ← hfacen]) ⟨e₁, rfl⟩ ⟨N.flip e₁, hfl₁⟩
    ⟨κn e₂, ⟨e₂, rfl⟩, Or.inr (by rw [← hfn₁, ← hfacen]; exact hface), hvert⟩
  obtain rfl : e₁' = e₁ := Q.injective k he₁'
  have hin : ∀ u, u ≠ e₁' → u ≠ N.flip e₁' → ∃ u', ι₁ u' = u := fun u h₁ h₂ =>
    (hL₁.mem_range_iff u).2 ⟨h₁, h₂⟩
  obtain ⟨e', he'⟩ := hin e₂ (fun e => hvert (by rw [e]))
    fun e => hvert (by rw [e, hfl₁, hloop₁])
  have he'' : κ₁ e' = d' := hLa.mem_range_iff (κn e₂) |> fun _ => by
    obtain ⟨-, -, -, -, -, _, _, _, _, hMa, -⟩ := id hLa
    exact hMa.injective ((hsq₁ e').trans ((congrArg κn he').trans hd'.symm))
  have hinja : Function.Injective ιa := by
    obtain ⟨-, -, -, -, -, _, _, _, _, hMa, -⟩ := id hLa
    exact hMa.injective
  have hfle' : κ₁ (N₁.flip e') = Ma.flip d' := hinja (by
    rw [hsq₁, hL₁.flip_apply, he', hfl₂, hLa.flip_apply, hd'])
  have hca' : ∀ f, ca.1 f ∈ Set.range κ₁ := fun f => by
    by_cases hf : f = Ma.face d'
    · obtain ⟨-, hb, -⟩ := id hLb
      exact ⟨e', by rw [hf, hb, he'']⟩
    · rw [hca f hf]
      exact Q₁.base_mem_range ba.2 f
  obtain ⟨c₁, A₁', hc₁, hc₁Y, Q₁', heq₁'⟩ := Q₁.exists_rebase ca.2
    (fun f => (ba.2 f).trans (ca.2 f).symm) (base_eq_of_leftDualColours_ne_none Ya hcaY) hca'
  have hz₁ : ∃ z', ι₁ z' = z₁ := hin _
    (fun e => hne₁ (by
      have := hz₁f
      rw [e, ← hfn₁, ← hfacen] at this
      exact this))
    fun e => hvert (by
      have hc := ((N.face_eq_iff _ _).1 hface.symm).eq_of_left e
      rw [← hc, hfl₁, hloop₁])
  obtain ⟨z', hz'⟩ := hz₁
  have hz'v : Ma.vert (κ₁ z') ≠ Ma.vert d' := fun e => by
    obtain ⟨-, -, -, -, -, _, _, K₁, K₂, hMa, _, _, hw₁, hw₂, -⟩ := id hLa
    have := hMa.vert_eq hw₁ hw₂ hloop₁ e
    rw [hsq₁, hz', hd', hz₁v] at this
    exact hvert this.symm
  have hz'f : Ma.face (κ₁ z') = Ma.face d' := by
    obtain ⟨hr, -, -, -, -, _, g, K₁, K₂, hMa, _, _, hw₁, hw₂, -⟩ := id hLa
    rw [hMa.face_eq_new_of_face hw₁ hw₂ hr (x := κ₁ z') (Or.inr (by rw [hsq₁, hz', hz₁f])),
      hMa.face_eq_new_of_face hw₁ hw₂ hr (x := d')
        (Or.inr (by rw [hd', ← hfn₁, ← hfacen, hface]))]
  obtain ⟨D₂, V₂, E₂, F₂, _, N₂, p₂, b₂, Z₂, κ₂, ι₂, e₂', l₂, A₂, L₂, Q₂, hL₂, he₂', hsq₂, hl₂,
      heq₂⟩ := Q₁'.exists_mergeSquare hdim ca.2 ⟨Ya, rfl⟩ hLb' hloop' hne' ⟨e', he''⟩
    ⟨N₁.flip e', hfle'⟩ ⟨κ₁ z', ⟨z', rfl⟩, Or.inl hz'f, hz'v⟩
  obtain rfl : e₂' = e' := Q₁.injective k (he₂'.trans he''.symm)
  have hinjb : Function.Injective ιb := by
    obtain ⟨-, -, -, -, -, _, _, _, _, hMb, -⟩ := id hLb
    exact hMb.injective
  have hrootn : ∃ u, ι₁ u = y₀ := by
    refine hin _ ?_ ?_ <;> intro e <;>
      refine ((hΓ (κn y₀)).1 (by rw [hy₀]; exact h.cutRim.edge_rim b₀)) ?_ <;> simp [e, hfl₁]
  obtain ⟨u₁, hu₁⟩ := hrootn
  have hu₁' : κ₁ u₁ = ιb (jb b₀) := hinja (by
    rw [hsq₁, hu₁]
    exact P.injective k (hy₀.trans ((hj₀ b₀).symm.trans (congrArg κ₀ (hjb b₀).symm))))
  obtain ⟨y, hy⟩ : ∃ y, ι₂ y = u₁ := (hL₂.mem_range_iff u₁).2 (by
    have hmem := (hLb.mem_range_iff _).1 ⟨jb b₀, rfl⟩
    refine ⟨fun e => hmem.1 ?_, fun e => hmem.2 ?_⟩ <;> rw [← hu₁', e]
    exacts [he'', hfle'])
  have hy' : κ₂ y = jb b₀ := hinjb ((hsq₂ y).trans ((congrArg κ₁ hy).trans hu₁'))
  have hcb' : ∀ f, cb.1 f ∈ Set.range κ₂ := fun f => by
    by_cases hf : f = Mb.face (jb b₀)
    · exact ⟨y, by rw [hf, hB.base_root, hy']⟩
    · rw [hcb f hf]
      exact Q₂.base_mem_range bb.2 f
  obtain ⟨c₂, A₂', hc₂, hc₂Y, Q₂', heq₂'⟩ := Q₂.exists_rebase cb.2
    (fun f => (bb.2 f).trans (cb.2 f).symm) (base_eq_of_leftDualColours_ne_none Yb hcbY) hcb'
  have hQ₁b := Q₁.face_base' k ba.2
  have hQ₂b := Q₂.face_base' k bb.2
  refine ⟨D₁, V₁, E₁, F₁, ‹_›, N₁, p₁, b₁, c₁, Z₁, hc₁, hc₁Y, ι₁, L₁, e₂', D₂, V₂,
    E₂, F₂, ‹_›, N₂, p₂, b₂, c₂, Z₂, hc₂, hc₂Y, ι₂, L₂, y, hL₁, hL₂, he',
    fun f hf => ?_, by rw [hy, hu₁], ?_, fun f hf => ?_, ?_⟩
  · refine (congrArg c₁ (hQ₁b f).symm).trans (Q₁'.base'_face_eq ca.2 ?_)
    rw [hca _ (by rw [← he'', Ne, ← Q₁.face_eq_iff k, hQ₁b]; exact hf), Q₁.base_eq k ba.2]
  · exact Q₂'.base'_face_eq cb.2 (by rw [hy']; exact hB.base_root)
  · refine (congrArg c₂ (hQ₂b f).symm).trans (Q₂'.base'_face_eq cb.2 ?_)
    rw [hcb _ (by rw [← hy', Ne, ← Q₂.face_eq_iff k, hQ₂b]; exact hf), Q₂.base_eq k bb.2]
  intro T σ pp dd hS
  have hj : ∀ b, κ₀ (ιa (ιb (jb b))) = j b := fun b => (congrArg κ₀ (hjb b)).trans (hj₀ b)
  have hlist : l₂ = l.map jb := by
    refine List.map_injective_iff.2 ((P.injective k).comp (hinja.comp hinjb)) ?_
    rw [← List.map_map, ← List.map_map, hl₂, hl₁, hl, List.map_map]
    exact (List.map_congr_left fun b _ => hj b).symm
  have hpsgn : ∀ b, pb.1 (Mb.flip (jb b)) = sgn b := fun b => by
    rw [hpb, hpa, hLb.flip_apply, hLa.flip_apply, hjb, P.orientation_eq k, hjflip, hp]
  obtain ⟨f₀, hT, -, -, hobj⟩ := hS.isTreeSphere_of_chain (hB.reorient hpsgn) (hlist ▸ Q₂')
  obtain rfl : f₀ = N₂.face y := by
    refine (hT.face_base f₀).symm.trans ((Q₂'.face_eq_iff k _ _).2 ?_)
    refine hB.eq_of_none _ _ (Option.map_eq_none_iff.1
      ((Q₂'.colour_eq k cb.2 f₀).trans hT.ordinary)) ?_
    rw [hy']
    exact hB.band.cutRim.face_rim b₀
  refine ⟨hT, hobj, fun z hz B e => ?_⟩
  -- the fixed graph on one cell around the band
  set v := extendedReorient k M o q base.1 (leftDualColours Y) z
  set u := L v
  have hmoves := (BandMoves.reorient (k := k) base Y ho).trans PL
  obtain ⟨x, hx, hxe, hxv⟩ := hval u (hmoves.mapsTo_fixedNets hdim hz)
  refine ⟨Db, Vb, Eb, Fb, ‹_›, Mb, ob, cb, Yb, Γb, jb, discb, hB, pb, hpsgn,
    ⟨w ^ m.length • x, Submodule.smul_mem _ _ hx⟩, fun g θ => ?_, D₂, V₂, E₂, F₂, ‹_›, N₂, p₂, c₂,
    Z₂, κ₂, A₂', N₂.face y, hT, e, hlist ▸ Q₂', ?_⟩
  · rw [map_smul, smul_eq_mul, hxv g θ]
    refine Eq.trans ?_ (hv g θ r w z).symm
    rw [Nat.zero_add]
    rfl
  · refine congrArg (fun t => evalTree k p₂ hT t ≫ eqToHom _) ?_
    rw [map_smul, map_smul]
    refine congrArg (w ^ m.length • ·) ?_
    have hA : extendedReorient k M₀ q₀ p₀ base₀ (leftDualColours Y₀) (L v) =
        A₀ (extendedReorient k M o p base.1 (leftDualColours Y) z) := by
      have hpq : extendedReorient k M q p base.1 (leftDualColours Y) v =
          extendedReorient k M o p base.1 (leftDualColours Y) z :=
        extendedReorient_trans_of_or o q p (fun x => by
          by_cases hx : M.edge x ∈ Γ <;> simp [q, hx]) base.1 _ z
      have := hT' (extendedReorient k M q p base.1 (leftDualColours Y) v)
      rw [hpq] at this
      rw [← eq_of_heq (hL v v HEq.rfl)]
      refine (extendedReorient k M₀ p₀ q₀ base₀ (leftDualColours Y₀)).injective ?_
      rw [this, ← hpq]
      exact ((extendedReorient k M₀ p₀ q₀ base₀ _).apply_symm_apply _).trans
        (congrArg T' ((extendedReorient k M p q base.1 _).apply_symm_apply v).symm)
    have hka : ∀ t, ((extendedReorient k Ma oa pa ba.1 (leftDualColours Ya)).toLinearMap ∘ₗ La ∘ₗ
        (extendedReorient k M₀ q₀ p₀ base₀ (leftDualColours Y₀)).symm.toLinearMap)
          (extendedReorient k M₀ q₀ p₀ base₀ (leftDualColours Y₀) t) =
        extendedReorient k Ma oa pa ba.1 (leftDualColours Ya) (La t) := fun t => by simp
    have hkb : ∀ t, ((extendedReorient k Mb ob pb bb.1 (leftDualColours Yb)).toLinearMap ∘ₗ Lb ∘ₗ
        (extendedReorient k Ma oa pa ca.1 (leftDualColours Ya)).symm.toLinearMap)
          (extendedReorient k Ma oa pa ca.1 (leftDualColours Ya) t) =
        extendedReorient k Mb ob pb bb.1 (leftDualColours Yb) (Lb t) := fun t => by simp
    rw [hxe]
    refine Eq.trans ?_ (congrArg A₂' (extendedReorient_extendedRebase _ _ _).symm)
    refine Eq.trans ?_ (heq₂' _)
    refine congrArg (extendedRebase k p₂ hc₂ hc₂Y)
      (Eq.trans ?_ ((heq₂ _).symm.trans (congrArg A₂ (hkb _))))
    refine congrArg L₂ ?_
    refine Eq.trans ?_ (congrArg A₁' (extendedReorient_extendedRebase (p := pa) _ _ _).symm)
    refine Eq.trans ?_ (heq₁' _)
    refine congrArg (extendedRebase k p₁ hc₁ hc₁Y)
      (Eq.trans ?_ ((heq₁ _).symm.trans (congrArg A₁ (hka _))))
    refine congrArg L₁ ?_
    rw [← hA]

end ShortProofs.TuraevViroExtended

end
