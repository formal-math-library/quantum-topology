/-
One outer arc of a braiding erased beside a band.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreeEquiv
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidCells
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistBandSide
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorCentre
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistBandSteps

/-!
# One side of the braiding on bands

A band on the decomposition by six paths whose spine leaves out an outer arc is, after the erasure
of that path, one cell around a band.  The erasures carry fixed graphs to fixed graphs and keep
the functionals up to the scalar of the inner points of the path.

## Main results

* `IsBandIn.exists_braidSide`: the side.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours base_eq_of_leftDualColours_ne_none)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {N : ℕ} {M : CombinatorialMapB D V E F}
  {p : Fin 6 → Fin (N + 1) → D} {o q : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {Rm κ : Type t} [Finite Rm] [Fintype κ] {S : BandShape C Rm κ} {Γ : Set E} {j : Rm → D}
  {disc : κ → F} {pair : Rm → Rm} {b₀ : Rm} {sgn : Rm → Bool}

omit [IsAlgClosed k] [IsSpherical C] in
/-- Equal boundary values keep fixed graphs. -/
theorem extendedPrecomp_eqToHom_mem_fixedNets {base : F → D} {Z Z' : F → Option (Center C)}
    (e : ∀ f, Z' f = Z f) {x : extendedSpace k C M o base Z} (hx : x ∈ fixedNets k M o base Z) :
    extendedPrecomp (fun f => eqToHom (congrArg discSource (e f))) x ∈
      fixedNets k M o base Z' :=
  extendedPrecomp_mem_fixedNets k (fun f => isDiscHom_eqToHom (e f)) hx

open Classical in
/-- **One outer arc erased beside a band.** -/
theorem IsBandIn.exists_braidSide
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (w : k) (h : IsBraidSteps M p)
    (hq : ∀ i (a : Fin N), q.1 (p i a.succ) = q.1 (p i a.castSucc))
    (hsgn : ∀ b, q.1 (M.flip (j b)) = sgn b)
    (hY : ∀ i a, Y (M.face (p i a)) = none)
    (hY' : ∀ i a, Y (M.face (M.flip (p i a))) = none ↔ 3 ≤ i)
    (hbS : ∀ f, base.1 f ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0,
      M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)),
      M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))])
    (hB : IsBandIn S M o base Y Γ j disc) (hs : hB.cutRim.IsCutSphere k C o base)
    {i : Fin 6} (hi : i = 3 ∨ i = 5) {e e' : D}
    (hee : e = p i 0 ∧ e' = M.flip (p i (Fin.last N)) ∨
      e = M.flip (p i (Fin.last N)) ∧ e' = p i 0)
    (hΓ : ∀ x, M.edge x ∈ Γ ↔
      (∀ v ∈ pathVertices p i, x ≠ v ∧ x ≠ M.rot v) ∧ x ≠ e ∧ x ≠ e')
    (hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none)
    (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
    (hv : M.vert (j b₀) ≠ M.vert (M.flip (j b₀))) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (o' : Orientation M') (b' : F' → D') (Z' : F' → Option (Center C)) (ι : D' → D)
      (T : extendedSpace k C M q base.1 (leftDualColours Y) →ₗ[k] extendedSpace k C M' o' b' Z')
      (bB : F' → D') (hB' : ∀ f, M'.face (b' f) = M'.face (bB f))
      (hBY : ∀ f, Z' f ≠ none → b' f = bB f) (d : D')
      (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁) (κ₁ : D₁ → D')
      (o₁ : Orientation M₁) (b₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f})
      (Y₁ : F₁ → Option (Center C)) (hc : EraseCompatible M' M₁ κ₁ d o' o₁ bB b₁.1)
      (hn : leftDualColours Y₁ (hc.1.faceMap (M'.face d)) = none)
      (hZ : ∀ f, leftDualColours Y₁ (hc.1.faceMap f) = Z' f),
      VertexChain k M q base.1 (leftDualColours Y) M' o' b' Z' ι (pathVertices p i) T ∧
      ι d = e ∧ ι (M'.flip d) = e' ∧
      κ₁ (b₁.1 (hc.1.faceMap (M'.face d))) = (M'.rot⁻¹ * M'.flip) d ∧
      (∀ f, f ≠ M'.face d → f ≠ M'.face (M'.flip d) → b' f = bB f) ∧
      ((base.1 (M.face e) = e ∧ base.1 (M.face e') = e') → b' = bB) ∧
      ((∀ y, M.edge y ∈ Γ → y ∈ Set.range (ι ∘ κ₁)) ∧
        (∀ y, ι (κ₁ (M₁.flip y)) = M.flip (ι (κ₁ y))) ∧
        (∀ y, M.edge (M.rot (ι (κ₁ y))) ∈ Γ → ι (κ₁ (M₁.rot y)) = M.rot (ι (κ₁ y))) ∧
        ∀ y, o₁.1 y = q.1 (ι (κ₁ y))) ∧
      ∀ (b₂ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}) (_ : ∀ f, Y₁ f ≠ none → b₁.1 f = b₂.1 f)
        (x₀ : D₁), ι (κ₁ x₀) = j b₀ → b₂.1 (M₁.face x₀) = x₀ →
        ∀ (hb₁ : ∀ f, M₁.face (b₁.1 f) = M₁.face (b₂.1 f))
          (hbY : ∀ f, leftDualColours Y₁ f ≠ none → b₁.1 f = b₂.1 f),
        ∃ (Γ₁ : Set E₁) (j₁ : Rm → D₁) (disc₁ : κ → F₁),
          (∀ b, ι (κ₁ (j₁ b)) = j b) ∧
          (∀ b, o₁.1 (M₁.flip (j₁ b)) = sgn b) ∧
          ∃ (oA : Orientation M₁) (h₁ : IsOneCellBand k S pair b₀ M₁ oA b₂ Y₁ Γ₁ j₁ disc₁),
            ∀ x ∈ fixedNets k M o base.1 (leftDualColours Y),
              ∃ hy : extendedReorient k M₁ o₁ oA b₂.1 (leftDualColours Y₁)
                  (w ^ N • extendedRebase k o₁ hb₁ hbY (extendedEraseEdgeNet k hc hn
                    (extendedPrecomp (fun f => eqToHom (congrArg discSource (hZ f)))
                      (extendedRebase k o' hB' hBY
                        (T (extendedReorient k M o q base.1 (leftDualColours Y) x)))))) ∈
                  fixedNets k M₁ oA b₂.1 (leftDualColours Y₁),
                ∀ g θ, h₁.band.bandNet h₁.sphere g θ r w (⟨_, hy⟩ :
                    fixedNets k M₁ oA b₂.1 (leftDualColours Y₁)).1 =
                  hB.bandNet hs g θ r w x := by
  have hLmem : ∀ x ∈ [e, e'], ∀ v ∈ pathVertices p i, x ≠ v ∧ x ≠ M.rot v := fun x hx v hv =>
    (h.mem_ends_iff x).1 (by
      rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hi with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        rcases hx with rfl | rfl <;> simp) i v hv
  obtain ⟨hfne, hvne⟩ := h.face_ne_and_vert_ne k hq base.2 hbS (leftDualColours Y) hi
  obtain ⟨hf, hvert⟩ : M.face e ≠ M.face e' ∧ M.vert e ≠ M.vert e' := by
    rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hfne, hvne⟩, ⟨hfne.symm, hvne.symm⟩]
  obtain ⟨Dp, Vp, Ep, Fp, _, P, p', c, YP, ι, T, bB, hB', hBY, d, D₁, V₁, E₁, F₁, _, M₁, κ₁, o₁,
    b₁, Y₁, hc, hn, hZ, hP, ⟨hd, hd'⟩, hbB, hnew, ⟨hY₁, -, -⟩, ⟨hrange, hflip, hturn, hvert₁⟩, oA,
    hoA, Γ₁, hΓ₁, j₁, hj₁, disc₁, -, h₁, hs₁, hval⟩ :=
    hB.exists_erasedPath hdim hs (p := q) (L := pathVertices p i)
      (fun v hv => ⟨(h.rot_pathVertices hv).1, (h.rot_pathVertices hv).2,
        h.orientation_pathVertices hq hv⟩)
      (by simpa using h.nodup_vertices (is := [i]) (List.nodup_singleton i))
      (fun a v b he => (h.pathVertices_reached (is := [i])
        ((List.flatMap_singleton ..).trans he)).imp_left fun hS u hu =>
          (h.mem_ends_iff _).1 hS i u hu)
      (fun f v hv => (h.mem_ends_iff _).1 (hbS f) i v hv) (hLmem e (by simp)) (hLmem e' (by simp))
      ⟨p i 0, M.flip (p i (Fin.last N)), hee.imp (fun h => ⟨h.1.symm, h.2.symm⟩)
          (fun h => ⟨h.2.symm, h.1.symm⟩), N, h.iterate_flip_rot i (Fin.last N),
        fun m hm => ⟨p i (⟨m, hm⟩ : Fin N).succ,
          List.mem_map_of_mem (List.mem_reverse.2 (List.mem_finRange _)), Or.inr (by
            have := h.iterate_flip_rot i (Fin.castSucc ⟨m, hm⟩)
            rw [Fin.val_castSucc, Fin.val_mk] at this
            rw [this, (h.inner i _).2])⟩⟩ hvert hf hΓ
  have hinj := VertexChain.injective k hP
  have hbase : ∀ f, f ≠ P.face d → f ≠ P.face (P.flip d) → c f = bB f := fun f h₁ h₂ => by
    refine hinj ((hP.base_eq k base.2 f).symm.trans ?_)
    have hff : M.face (ι (c f)) = M.face (ι (bB f)) := (hP.face_eq_iff k _ _).1 (hB' f)
    have hne : ι (bB f) ≠ e ∧ ι (bB f) ≠ e' := by
      refine ⟨fun e₁ => h₁ ?_, fun e₁ => h₂ ?_⟩ <;>
        rw [← hP.face_base' k base.2 f, hB' f]
      exacts [congrArg _ (hinj (e₁.trans hd.symm)), congrArg _ (hinj (e₁.trans hd'.symm))]
    obtain ⟨g, hg⟩ := ((hbB f).resolve_left hne.1).resolve_left hne.2
    rw [hff, hg, base.2]
  refine ⟨Dp, Vp, Ep, Fp, ‹_›, P, p', c, leftDualColours YP, ι, T, bB, hB', hBY, d, D₁, V₁, E₁, F₁,
    ‹_›, M₁, κ₁, o₁, b₁, Y₁, hc, hn, hZ, hP, hd, hd', hnew, hbase, ?_,
    ⟨fun y hy => (hrange y).2 hy, hflip, fun y hy => ?_, fun y => ?_⟩, ?_⟩
  · rintro ⟨he₀, he₁⟩
    funext f
    refine hinj ((hP.base_eq k base.2 f).symm.trans ?_)
    by_cases h₁ : f = P.face d
    · rw [h₁, hc.2.2.1, hd, (hP.face_eq_iff k _ _).1 (hP.face_base' k base.2 (P.face d)), hd, he₀]
    by_cases h₂ : f = P.face (P.flip d)
    · rw [h₂, hc.2.2.2.1, hd', 
        (hP.face_eq_iff k _ _).1 (hP.face_base' k base.2 (P.face (P.flip d))),
        hd', he₁]
    rw [hP.base_eq k base.2, hbase f h₁ h₂]
  · obtain ⟨n, hn, hlt⟩ := hturn y
    rcases n with _ | n
    · exact hn
    · exact absurd hy (by simpa using hlt 0 n.succ_pos)
  · rw [hc.2.1, hP.orientation_eq k]
  intro b₂ hb₂ x₀ hx₀ hx₀' hb₁ hbY
  have h₂ := h₁.rebase hb₂
  have hs₂ : h₂.cutRim.IsCutSphere k C oA b₂ := h₁.cutRim.isCutSphere_rebase hs₁
  have hYdisc : ∀ q : Fin 6, q < 3 → ∀ a, leftDualColours Y (M.face (M.flip (p q a))) ≠ none :=
    fun q hq a hn => not_le.2 hq ((hY' q a).1 (Option.map_eq_none_iff.1 hn))
  have hside : ∀ x, Y (M.face x) = none → M.face x = M.face e ∨ M.face x = M.face e' :=
    fun x hx => by
      have := h.face_eq_or k hq base.2 hbS (leftDualColours Y) hi hYdisc (x := x)
        (Option.map_eq_none_iff.2 hx)
      rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [this, this.symm]
  have hY₁x : ∀ x, Y₁ (M₁.face x) = none ↔ Y (M.face (ι (κ₁ x))) = none := fun x => by
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := h₁.cutRim.mem_range.2 ⟨hx, hΓ₁ _⟩
      rw [← hb, hj₁]
      exact hB.cutRim.face_rim b
    · intro hx
      obtain ⟨b, hb⟩ := hB.cutRim.mem_range.2 ⟨hx, (hrange _).1 ⟨x, rfl⟩⟩
      rw [show x = j₁ b from hc.1.injective (hinj (hb.symm.trans (hj₁ b).symm))]
      exact h₁.cutRim.face_rim b
  have hinj₁ : ∀ {x y}, ι (κ₁ x) = ι (κ₁ y) → x = y := fun hxy => hc.1.injective (hinj hxy)
  have hone : ∀ f f', Y₁ f = none → Y₁ f' = none → f = f' := fun f f' hf hf' => by
    obtain ⟨x, rfl⟩ := M₁.face_surjective f
    obtain ⟨x', rfl⟩ := M₁.face_surjective f'
    rw [← hc.1.faceMap_face, ← hc.1.faceMap_face]
    have key : ∀ z, M.face (ι z) = M.face e ∨ M.face (ι z) = M.face e' →
        hc.1.faceMap (P.face z) = hc.1.faceMap (P.face d) := by
      rintro z (hz | hz)
      · rw [(hP.face_eq_iff k z d).2 (by rw [hd, hz])]
      · rw [(hP.face_eq_iff k z (P.flip d)).2 (by rw [hd', hz]), hc.faceMap_face_flip]
    rw [key _ (hside _ ((hY₁x x).1 hf)), key _ (hside _ ((hY₁x x').1 hf'))]
  obtain ⟨hcomp, heuler⟩ := h₂.cutRim.sphere_of_one_cell (fun f g => hone f g) hΓ₁ hroot b₀
  have key : IsOneCellBand k S pair b₀ M₁ oA b₂ Y₁ Γ₁ j₁ disc₁ := by
    refine ⟨h₂, hs₂, hone, fun e₁ => ?_, fun b hb => hinj₁ ?_, fun b hb hn₁ => hpair' b hb ?_,
      ?_, ?_, hroot, hcomp, heuler⟩
    · obtain ⟨x, rfl⟩ := M₁.edge_surjective e₁
      obtain ⟨⟨q, a, s⟩, hs'⟩ := h.bijective.2 (ι (κ₁ x))
      dsimp only at hs'
      cases s with
      | true =>
        obtain ⟨b, hb⟩ := h₂.cutRim.mem_range.2
          ⟨show Y₁ (M₁.face x) = none from (hY₁x x).2 (hs' ▸ hY q a), hΓ₁ _⟩
        exact ⟨b, congrArg _ hb⟩
      | false =>
        obtain ⟨b, hb⟩ := h₂.cutRim.mem_range.2
          ⟨show Y₁ (M₁.face (M₁.flip x)) = none from (hY₁x _).2 (by
            rw [hflip, ← hs']
            exact (congrArg (fun z => Y (M.face z)) (M.flip_flip _)).trans (hY q a)), hΓ₁ _⟩
        exact ⟨b, by rw [hb, M₁.edge_flip_eq]⟩
    · rw [hflip, hj₁, hj₁, hpair b hb]
    · rw [← hj₁ b, ← hflip]
      exact (hY₁x _).1 hn₁
    · obtain rfl : x₀ = j₁ b₀ := hinj₁ (hx₀.trans (hj₁ b₀).symm)
      exact hx₀'
    · rw [Ne, hvert₁, hflip, hj₁]
      exact hv
  have hreo : ∀ {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
      (a a' : Orientation M') (b : F' → D') (W : F' → Option (Center C))
      (y : extendedSpace k C M' a b W), y ∈ fixedNets k M' a b W →
      extendedReorient k M' a a' b W y ∈ fixedNets k M' a' b W :=
    fun a a' b W y hy => (map_fixedNets_of_equiv k (extendedReorient k _ a a' b W) (Equiv.refl _)
      fun pt X => extendedReorient_comp_extendedLoops k a a' b W (loopAt pt X)).le ⟨y, hy, rfl⟩
  refine ⟨Γ₁, j₁, disc₁, hj₁, fun b => ?_, oA, key, fun x hx => ⟨hreo _ _ _ _ _
    (Submodule.smul_mem _ _
      (extendedRebase_mem_fixedNets k hb₁ hbY (extendedEraseEdgeNet_mem_fixedNets k hc hn
        (extendedPrecomp_eqToHom_mem_fixedNets hZ (extendedRebase_mem_fixedNets k hB' hBY
          ((hP.injOn_fixedNets k hdim).1 (hreo _ _ _ _ _ hx))))))), fun g θ => ?_⟩⟩
  · rw [hc.2.1, hP.orientation_eq k, hflip, hj₁]
    exact hsgn b
  have hlen : (pathVertices p i).length = N := by simp [pathVertices]
  rw [hval g θ r w x, hlen]
  refine (congrArg (key.band.bandNet key.sphere g θ r w)
    (map_smul (extendedReorient k M₁ o₁ oA b₂.1 (leftDualColours Y₁)) _ _)).trans
      ((map_smul (key.band.bandNet key.sphere g θ r w) _ _).trans ?_)
  refine congrArg (w ^ N * ·) (Eq.trans ?_ (h₁.bandNet_rebase r hb₂ h₂ hs₁ hs₂ g θ w _))
  exact congrArg (h₂.bandNet hs₂ g θ r w) (extendedReorient_extendedRebase _ _ _)

end ShortProofs.TuraevViroExtended
