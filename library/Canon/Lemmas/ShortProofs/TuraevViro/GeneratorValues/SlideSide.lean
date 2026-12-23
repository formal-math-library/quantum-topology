/-
One path erased beside a band, leaving one cell around it, for another orientation.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreeEquiv
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistBandSide
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorCentre

/-!
# One side of a slide on bands

A band whose spine leaves out one subdivided edge of a decomposition is, after the erasure of
this path, one cell around the band.  A fixed graph becomes a fixed graph there with the same
functionals, which is known also for the orientation `p` along the paths.

## Main results

* `extendedReorient_mem_fixedNets`: changes of orientation keep fixed graphs.
* `IsBandIn.exists_slideSide`: the side.

## Main definitions

* `PathErasure`: what the erasure leaves.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours base_eq_of_leftDualColours_ne_none)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

omit [IsAlgClosed k] [IsSpherical C] in
/-- A change of orientation keeps fixed graphs. -/
theorem extendedReorient_mem_fixedNets {o o' : Orientation M} {base : F → D}
    {Z : F → Option (Center C)} {x : extendedSpace k C M o base Z}
    (hx : x ∈ fixedNets k M o base Z) :
    extendedReorient k M o o' base Z x ∈ fixedNets k M o' base Z := by
  rw [← map_fixedNets_of_equiv k (extendedReorient k M o o' base Z) (Equiv.refl V) fun q X =>
    extendedReorient_comp_extendedLoops k o o' base Z (loopAt q X)]
  exact ⟨x, hx, rfl⟩

/-- What the erasure of the path of `l` from `e` to `e'` beside a band leaves: one cell around
the band, with the fixed graphs that have its functionals. -/
structure PathErasure (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
    {Rm κ : Type t} [Finite Rm] [Fintype κ] {S : BandShape C Rm κ} {Γ : Set E} {j : Rm → D}
    {disc : κ → F}
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (w : k) (hB : IsBandIn S M o base Y Γ j disc) (hs : hB.cutRim.IsCutSphere k C o base)
    (pair : Rm → Rm) (b₀ : Rm) (p : Orientation M) (l : List D) (e e' : D) where
  /-- The darts after the vertices. -/
  Dart : Type t
  /-- The vertices after the vertices. -/
  Vertex : Type t
  /-- The edges after the vertices. -/
  Edge : Type t
  /-- The cells after the vertices. -/
  Cell : Type t
  [finite : Finite Dart]
  map : CombinatorialMapB Dart Vertex Edge Cell
  orientation : Orientation map
  base' : Cell → Dart
  colour : Cell → Option (Center C)
  dartBelow : Dart → D
  chainMap : extendedSpace k C M p base.1 (leftDualColours Y) →ₗ[k]
    extendedSpace k C map orientation base' colour
  baseEnds : Cell → Dart
  face_ends : ∀ f, map.face (base' f) = map.face (baseEnds f)
  ends_disc : ∀ f, colour f ≠ none → base' f = baseEnds f
  dart : Dart
  /-- The darts after the edge. -/
  Dart₁ : Type t
  /-- The vertices after the edge. -/
  Vertex₁ : Type t
  /-- The edges after the edge. -/
  Edge₁ : Type t
  /-- The cells after the edge. -/
  Cell₁ : Type t
  [finite₁ : Finite Dart₁]
  map₁ : CombinatorialMapB Dart₁ Vertex₁ Edge₁ Cell₁
  dartBelow₁ : Dart₁ → Dart
  alongPaths : Orientation map₁
  bandOrientation : Orientation map₁
  base₁ : {b : Cell₁ → Dart₁ // ∀ f, map₁.face (b f) = f}
  base₂ : {b : Cell₁ → Dart₁ // ∀ f, map₁.face (b f) = f}
  colour₁ : Cell₁ → Option (Center C)
  compatible : EraseCompatible map map₁ dartBelow₁ dart orientation alongPaths baseEnds base₁.1
  ordinary : leftDualColours colour₁ (compatible.1.faceMap (map.face dart)) = none
  colour_eq : ∀ f, leftDualColours colour₁ (compatible.1.faceMap f) = colour f
  face_band : ∀ f, map₁.face (base₁.1 f) = map₁.face (base₂.1 f)
  band_disc : ∀ f, leftDualColours colour₁ f ≠ none → base₁.1 f = base₂.1 f
  spine₁ : Set Edge₁
  rim : Rm → Dart₁
  disc₁ : κ → Cell₁
  band : IsOneCellBand k S pair b₀ map₁ bandOrientation base₂ colour₁ spine₁ rim disc₁
  chain : VertexChain k M p base.1 (leftDualColours Y) map orientation base' colour dartBelow l
    chainMap
  dart_eq : dartBelow dart = e
  flip_dart_eq : dartBelow (map.flip dart) = e'
  ends_or : ∀ f, dartBelow (baseEnds f) = e ∨ dartBelow (baseEnds f) = e' ∨
    ∃ g, dartBelow (baseEnds f) = base.1 g
  ends_off : ∀ f, f ≠ map.face dart → f ≠ map.face (map.flip dart) → base' f = baseEnds f
  ends_eq : (base.1 (M.face e) = e ∧ base.1 (M.face e') = e') → base' = baseEnds
  rim_eq : ∀ b, dartBelow (dartBelow₁ (rim b)) = j b
  orientation_eq : ∀ x, alongPaths.1 x = p.1 (dartBelow (dartBelow₁ x))
  flip_eq : ∀ x, dartBelow (dartBelow₁ (map₁.flip x)) = M.flip (dartBelow (dartBelow₁ x))
  exists_net : ∀ x ∈ fixedNets k M o base.1 (leftDualColours Y),
    ∃ X : fixedNets k map₁ bandOrientation base₂.1 (leftDualColours colour₁),
      (∀ g θ, band.band.bandNet band.sphere g θ r w X.1 = hB.bandNet hs g θ r w x) ∧
      extendedReorient k map₁ bandOrientation alongPaths base₂.1 (leftDualColours colour₁) X.1 =
        w ^ l.length • extendedRebase k alongPaths face_band band_disc
          (extendedEraseEdgeNet k compatible ordinary
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (colour_eq f)))
              (extendedRebase k orientation face_ends ends_disc
                (chainMap (extendedReorient k M o p base.1 (leftDualColours Y) x)))))

variable {o p : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Y : F → Option (Center C)} {Rm κ : Type t} [Finite Rm] [Fintype κ] {S : BandShape C Rm κ}
  {Γ : Set E} {j : Rm → D} {disc : κ → F} {pair : Rm → Rm} {b₀ : Rm}

open Classical in
/-- **One path erased beside a band.** -/
theorem IsBandIn.exists_slideSide
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (w : k) (hB : IsBandIn S M o base Y Γ j disc) (hs : hB.cutRim.IsCutSphere k C o base)
    {l : List D} (hv : ∀ v ∈ l, M.rot (M.rot v) = v ∧ M.rot v ≠ v ∧ p.1 (M.rot v) = !p.1 v)
    (hnd : (l.map M.vert).Nodup)
    (hord : ∀ (a : List D) (v : D) (b : List D), l = a ++ v :: b →
      (∀ u ∈ l, M.flip v ≠ u ∧ M.flip v ≠ M.rot u) ∨ ∃ u ∈ a, M.flip v = M.rot u)
    (hb : ∀ f, ∀ v ∈ l, base.1 f ≠ v ∧ base.1 f ≠ M.rot v) {e e' : D}
    (he : ∀ v ∈ l, e ≠ v ∧ e ≠ M.rot v) (he' : ∀ v ∈ l, e' ≠ v ∧ e' ≠ M.rot v)
    (hpath : ∃ x y, (x = e ∧ y = e' ∨ x = e' ∧ y = e) ∧
      ∃ n, (⇑(M.flip * M.rot))^[n] (M.flip x) = y ∧ ∀ m < n, ∃ u ∈ l,
        (⇑(M.flip * M.rot))^[m] (M.flip x) = u ∨ (⇑(M.flip * M.rot))^[m] (M.flip x) = M.rot u)
    (hvert : M.vert e ≠ M.vert e') (hface : M.face e ≠ M.face e')
    (hΓ : ∀ x, M.edge x ∈ Γ ↔ (∀ v ∈ l, x ≠ v ∧ x ≠ M.rot v) ∧ x ≠ e ∧ x ≠ e')
    (hfull : ∀ x, M.edge x ∈ Γ → Y (M.face x) = none ∨ Y (M.face (M.flip x)) = none)
    (hcell : ∀ x, Y (M.face x) = none → M.face x = M.face e ∨ M.face x = M.face e')
    (hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none)
    (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
    (hv₀ : M.vert (j b₀) ≠ M.vert (M.flip (j b₀))) :
    Nonempty (PathErasure k r w hB hs pair b₀ p l e e') := by
  obtain ⟨Dp, Vp, Ep, Fp, _, P, p', c, YP, ι, T, bB, hB', hBY, d, D₁, V₁, E₁, F₁, _, M₁, κ₁, o₁,
    b₁, Y₁, hc, hn, hZ, hP, ⟨hd, hd'⟩, hbB, hnew, ⟨hY₁, -, -⟩, ⟨hrange, hflip, -, hvert₁⟩, oA,
    hoA, Γ₁, hΓ₁, j₁, hj₁, disc₁, -, h₁, hs₁, hval⟩ :=
    hB.exists_erasedPath hdim hs hv hnd hord hb he he' hpath hvert hface hΓ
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
  have hinj₁ : ∀ {x y}, ι (κ₁ x) = ι (κ₁ y) → x = y := fun hxy => hc.1.injective (hinj hxy)
  have hY₁x : ∀ x, Y₁ (M₁.face x) = none ↔ Y (M.face (ι (κ₁ x))) = none := fun x => by
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := h₁.cutRim.mem_range.2 ⟨hx, hΓ₁ _⟩
      rw [← hb, hj₁]
      exact hB.cutRim.face_rim b
    · intro hx
      obtain ⟨b, hb⟩ := hB.cutRim.mem_range.2 ⟨hx, (hrange _).1 ⟨x, rfl⟩⟩
      rw [show x = j₁ b from hinj₁ (hb.symm.trans (hj₁ b).symm)]
      exact h₁.cutRim.face_rim b
  have hnew₁ : ∀ f, Y₁ f = none → f = hc.1.faceMap (P.face d) := fun f hf => by
    obtain ⟨x, rfl⟩ := M₁.face_surjective f
    rw [← hc.1.faceMap_face]
    rcases hcell _ ((hY₁x x).1 hf) with hz | hz
    · rw [(hP.face_eq_iff k (κ₁ x) d).2 (by rw [hd, hz])]
    · rw [(hP.face_eq_iff k (κ₁ x) (P.flip d)).2 (by rw [hd', hz]), hc.faceMap_face_flip]
  -- the first side of the band
  let b₂ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f} :=
    ⟨Function.update b₁.1 (M₁.face (j₁ b₀)) (j₁ b₀), fun f => by
      by_cases e₁ : f = M₁.face (j₁ b₀)
      · rw [e₁, Function.update_self]
      · rw [Function.update_of_ne e₁, b₁.2]⟩
  have hb₂ : ∀ f, Y₁ f ≠ none → b₁.1 f = b₂.1 f := fun f hf =>
    (Function.update_of_ne (fun e₁ : f = M₁.face (j₁ b₀) =>
      hf (e₁ ▸ h₁.cutRim.face_rim b₀)) _ _).symm
  have hbY : ∀ f, leftDualColours Y₁ f ≠ none → b₁.1 f = b₂.1 f := fun f hf =>
    hb₂ f fun e₁ => hf (Option.map_eq_none_iff.2 e₁)
  have h₂ := h₁.rebase hb₂
  have hs₂ : h₂.cutRim.IsCutSphere k C oA b₂ := h₁.cutRim.isCutSphere_rebase hs₁
  obtain ⟨hcomp, heuler⟩ := h₂.cutRim.sphere_of_one_cell
    (fun f g hf hg => (hnew₁ f hf).trans (hnew₁ g hg).symm) hΓ₁ hroot b₀
  have key : IsOneCellBand k S pair b₀ M₁ oA b₂ Y₁ Γ₁ j₁ disc₁ := by
    refine ⟨h₂, hs₂, fun f g hf hg => (hnew₁ f hf).trans (hnew₁ g hg).symm, fun e₁ => ?_,
      fun b hb => hinj₁ ?_, fun b hb hn₁ => hpair' b hb ?_, by simp [b₂], ?_, hroot,
      hcomp, heuler⟩
    · obtain ⟨x, rfl⟩ := M₁.edge_surjective e₁
      rcases hfull _ ((hrange _).1 ⟨x, rfl⟩) with hx | hx
      · obtain ⟨b, hb⟩ := h₂.cutRim.mem_range.2 ⟨(hY₁x x).2 hx, hΓ₁ _⟩
        exact ⟨b, congrArg _ hb⟩
      · obtain ⟨b, hb⟩ := h₂.cutRim.mem_range.2
          ⟨show Y₁ (M₁.face (M₁.flip x)) = none from (hY₁x _).2 (by rwa [hflip]), hΓ₁ _⟩
        exact ⟨b, by rw [hb, M₁.edge_flip_eq]⟩
    · rw [hflip, hj₁, hj₁, hpair b hb]
    · rw [← hj₁ b, ← hflip]
      exact (hY₁x _).1 hn₁
    · rw [Ne, hvert₁, hflip, hj₁]
      exact hv₀
  refine ⟨⟨Dp, Vp, Ep, Fp, P, p', c, leftDualColours YP, ι, T, bB, hB', hBY, d, D₁, V₁, E₁, F₁,
    M₁, κ₁, o₁, oA, b₁, b₂, Y₁, hc, hn, hZ, fun f => (b₁.2 f).trans (b₂.2 f).symm, hbY, Γ₁,
    j₁, disc₁, key, hP, hd, hd', hbB, hbase, ?_, hj₁,
    fun x => (hc.2.1 x).trans (hP.orientation_eq k _), hflip, fun x hx => ?_⟩⟩
  · rintro ⟨he₀, he₁⟩
    funext f
    refine hinj ((hP.base_eq k base.2 f).symm.trans ?_)
    by_cases h₁ : f = P.face d
    · rw [h₁, hc.2.2.1, hd, (hP.face_eq_iff k _ _).1 (hP.face_base' k base.2 (P.face d)), hd, he₀]
    by_cases h₂ : f = P.face (P.flip d)
    · rw [h₂, hc.2.2.2.1, hd', (hP.face_eq_iff k _ _).1
        (hP.face_base' k base.2 (P.face (P.flip d))),
        hd', he₁]
    rw [hP.base_eq k base.2, hbase f h₁ h₂]
  set y := extendedEraseEdgeNet k hc hn
    (extendedPrecomp (fun f => eqToHom (congrArg discSource (hZ f)))
      (extendedRebase k p' hB' hBY (T (extendedReorient k M o p base.1 (leftDualColours Y) x))))
  have hy : y ∈ fixedNets k M₁ o₁ b₁.1 (leftDualColours Y₁) :=
    extendedEraseEdgeNet_mem_fixedNets k hc hn
      (extendedPrecomp_mem_fixedNets k (fun f => isDiscHom_eqToHom (hZ f))
        (extendedRebase_mem_fixedNets k hB' hBY
          ((hP.injOn_fixedNets k hdim).1 (extendedReorient_mem_fixedNets hx))))
  refine ⟨⟨w ^ l.length • extendedRebase k oA (fun f => (b₁.2 f).trans (b₂.2 f).symm) hbY
    (extendedReorient k M₁ o₁ oA b₁.1 (leftDualColours Y₁) y), Submodule.smul_mem _ _
      (extendedRebase_mem_fixedNets k _ _ (extendedReorient_mem_fixedNets hy))⟩, fun g θ => ?_, ?_⟩
  · refine (map_smul (key.band.bandNet key.sphere g θ r w) _ _).trans ?_
    rw [hval g θ r w x]
    exact congrArg (w ^ l.length * ·) (h₁.bandNet_rebase r hb₂ h₂ hs₁ hs₂ g θ w _)
  · rw [map_smul]
    refine congrArg (w ^ l.length • ·) ((extendedReorient_extendedRebase _ _ _).trans ?_)
    refine congrArg (extendedRebase k o₁ _ _) ?_
    exact (extendedReorient k M₁ o₁ oA b₁.1 (leftDualColours Y₁)).symm_apply_apply y

end ShortProofs.TuraevViroExtended
