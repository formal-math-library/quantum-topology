/-
The discs of a colour pattern over a covering space.
-/
import Canon.Lemmas.Manifold3.ColourCover.Squares
import Canon.Lemmas.Port.Topology.DeckGroup
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The discs of a colour pattern over a covering space

Over a covering map each lifted disc is a copy of its disc, and two of different colours meet in
at most one copy of the arc below. So the lifts next to a lifted disc correspond to the discs next
to the disc below, the graph of lifted discs is medial for the deck group, and the lifted discs
are locally finite. Round a lifted square there are four lifted discs that make a square of the
graph.

## Main results

* `Manifold3.ColourPattern.LiftedFace.exists_disc`: a lifted disc is a disc over its disc.
* `Manifold3.ColourPattern.LiftedFace.exists_arc`: adjacent lifted discs meet in one arc.
* `Manifold3.ColourPattern.LiftedFace.bijOn_neighbours`: the neighbours of a lifted disc.
* `Manifold3.ColourPattern.isMedialGraph_faceGraph`: the graph is medial.
* `Manifold3.ColourPattern.encard_common_shaded`: two shaded ones share at most two neighbours.
* `Manifold3.ColourPattern.locallyFinite_liftedFace`: lifted discs are locally finite.
* `Manifold3.ColourPattern.exists_lifted_square_faces`: the discs round a lifted square.
-/

noncomputable section

open Set Topology TopManifold Metric
open scoped unitInterval

namespace Manifold3.ColourPattern

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] (P : ColourPattern N) {p : W → N}

/-- The lifted disc through a point over a disc. -/
def liftedFace (f : P.Face) (w : W) (hw : p w ∈ P.face f) : P.LiftedFace p :=
  ⟨(f, connectedComponentIn (p ⁻¹' P.face f) w), w, hw, rfl⟩

/-- The point lies in the lifted disc through it. -/
theorem mem_liftedFace {f : P.Face} {w : W} (hw : p w ∈ P.face f) :
    w ∈ (P.liftedFace f w hw).1.2 :=
  mem_connectedComponentIn hw

variable {P}

namespace LiftedFace

/-- A lifted disc lies over its disc. -/
theorem mem_face (u : P.LiftedFace p) {w : W} (hw : w ∈ u.1.2) : p w ∈ P.face u.1.1 := by
  obtain ⟨w₀, -, h⟩ := u.2
  rw [h] at hw
  exact connectedComponentIn_subset (p ⁻¹' P.face u.1.1) w₀ hw

/-- A lifted disc is the component of each of its points. -/
theorem eq_connectedComponentIn (u : P.LiftedFace p) {w : W} (hw : w ∈ u.1.2) :
    u.1.2 = connectedComponentIn (p ⁻¹' P.face u.1.1) w := by
  obtain ⟨w₀, -, h⟩ := u.2
  rw [h] at hw ⊢
  exact connectedComponentIn_eq hw

/-- Lifts of one disc with a common point are equal. -/
theorem eq_of_mem {u v : P.LiftedFace p} (h : u.1.1 = v.1.1) {w : W} (hu : w ∈ u.1.2)
    (hv : w ∈ v.1.2) : u = v :=
  Subtype.ext (Prod.ext h (by rw [u.eq_connectedComponentIn hu, v.eq_connectedComponentIn hv, h]))

/-- Lifted discs of one colour with a common point are equal. -/
theorem eq_of_mem_of_colour {u v : P.LiftedFace p} (h : P.colour u.1.1 = P.colour v.1.1) {w : W}
    (hu : w ∈ u.1.2) (hv : w ∈ v.1.2) : u = v :=
  eq_of_mem (P.face_injective h (u.mem_face hu) (v.mem_face hv)) hu hv

/-- **A lifted disc is a disc over its disc.** -/
theorem exists_disc (hp : IsCoveringMap p) (u : P.LiftedFace p) :
    ∃ L : closedBall (0 : ℂ) 1 → W, IsEmbedding L ∧ range L = u.1.2 ∧ IsEmbedding (p ∘ L) ∧
      range (p ∘ L) = P.face u.1.1 := by
  obtain ⟨⟨f, C⟩, w, hw, hC⟩ := u
  dsimp only at hw hC ⊢
  obtain ⟨e, he, hef⟩ := P.exists_disc f
  obtain ⟨z, hz⟩ := hef ▸ hw
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨L, ⟨hLz, hpL⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨e, he.continuous⟩ z w hz.symm
  have hpL' : ∀ x, p (L x) = e x := congrFun hpL
  have hemb : IsEmbedding (p ∘ L) := by rw [hpL]; exact he
  refine ⟨L, IsEmbedding.of_comp L.continuous hp.continuous hemb, ?_, hemb, by rw [hpL]; exact hef⟩
  have hsub : range L ⊆ p ⁻¹' P.face f :=
    range_subset_iff.2 fun x => show p (L x) ∈ _ from (hpL' x).symm ▸ hef ▸ mem_range_self x
  subst hC
  refine ((isPreconnected_range L.continuous).subset_connectedComponentIn ⟨z, hLz⟩
    hsub).antisymm fun x hx => ?_
  -- on the component the identity and the lift of the map to the disc agree
  have : PreconnectedSpace (connectedComponentIn (p ⁻¹' P.face f) w) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  let h := he.toHomeomorph
  let s : connectedComponentIn (p ⁻¹' P.face f) w → closedBall (0 : ℂ) 1 := fun y =>
    h.symm ⟨p y, hef.symm ▸
      (show (y : W) ∈ p ⁻¹' P.face f from connectedComponentIn_subset _ w y.2)⟩
  have hs : Continuous s :=
    h.symm.continuous.comp ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
  have hes : ∀ y, e (s y) = p y := fun y =>
    congrArg Subtype.val (h.apply_symm_apply ⟨p y, _⟩)
  have hsw : s ⟨w, mem_connectedComponentIn hw⟩ = z := he.injective ((hes _).trans hz.symm)
  have := congrFun (hp.eq_of_comp_eq (L.continuous.comp hs) continuous_subtype_val
    (funext fun y => (hpL' _).trans (hes y)) ⟨w, mem_connectedComponentIn hw⟩
    (by simp [hsw, hLz])) ⟨x, hx⟩
  exact ⟨s ⟨x, hx⟩, this⟩

/-- **A lifted disc maps one to one onto its disc.** -/
theorem bijOn (hp : IsCoveringMap p) (u : P.LiftedFace p) :
    BijOn p u.1.2 (P.face u.1.1) := by
  obtain ⟨L, -, hL, he, hf⟩ := u.exists_disc hp
  rw [← hL, ← hf]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [he.injective hxy]
  · rintro _ ⟨x, rfl⟩
    exact ⟨L x, ⟨x, rfl⟩, rfl⟩

/-- A lifted disc is compact. -/
theorem isCompact (hp : IsCoveringMap p) (u : P.LiftedFace p) : IsCompact u.1.2 := by
  obtain ⟨L, hL, hr, -, -⟩ := u.exists_disc hp
  exact hr ▸ isCompact_range hL.continuous

/-- A lifted disc is connected. -/
theorem isConnected (u : P.LiftedFace p) : IsConnected u.1.2 := by
  obtain ⟨w, hw, h⟩ := u.2
  exact h ▸ ⟨⟨w, mem_connectedComponentIn hw⟩, isPreconnected_connectedComponentIn⟩

/-- **Adjacent lifted discs meet in one arc**, over the whole arc below. -/
theorem exists_arc (hp : IsCoveringMap p) {u v : P.LiftedFace p} (h : (P.faceGraph p).Adj u v) :
    ∃ β : I → W, IsEmbedding β ∧ range β = u.1.2 ∩ v.1.2 ∧ IsEmbedding (p ∘ β) ∧
      range (p ∘ β) = P.face u.1.1 ∩ P.face v.1.1 := by
  obtain ⟨hne, w, hwu, hwv⟩ := h
  obtain ⟨α, hα, hαr⟩ := P.inter_arc _ _ hne ⟨p w, u.mem_face hwu, v.mem_face hwv⟩
  obtain ⟨t, ht⟩ : p w ∈ range α := hαr.symm ▸ ⟨u.mem_face hwu, v.mem_face hwv⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  obtain ⟨β, ⟨hβt, hpβ⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨α, hα.continuous⟩ t w ht.symm
  have hpβ' : ∀ x, p (β x) = α x := congrFun hpβ
  have hemb : IsEmbedding (p ∘ β) := by rw [hpβ]; exact hα
  have hin : ∀ u' : P.LiftedFace p, w ∈ u'.1.2 → range α ⊆ P.face u'.1.1 →
      range β ⊆ u'.1.2 := fun u' hw hsub => by
    rw [u'.eq_connectedComponentIn hw]
    exact (isPreconnected_range β.continuous).subset_connectedComponentIn ⟨t, hβt⟩
      (range_subset_iff.2 fun x => show p (β x) ∈ _ from
        (hpβ' x).symm ▸ hsub (mem_range_self x))
  refine ⟨β, IsEmbedding.of_comp β.continuous hp.continuous hemb, ?_, hemb,
    by rw [hpβ]; exact hαr⟩
  refine (subset_inter (hin u hwu (hαr.subset.trans inter_subset_left))
    (hin v hwv (hαr.subset.trans inter_subset_right))).antisymm ?_
  rintro y ⟨hyu, hyv⟩
  obtain ⟨x, hx⟩ : p y ∈ range α := hαr.symm ▸ ⟨u.mem_face hyu, v.mem_face hyv⟩
  exact ⟨x, (u.bijOn hp).injOn (hin u hwu (hαr.subset.trans inter_subset_left) ⟨x, rfl⟩) hyu
    ((hpβ' x).trans hx)⟩

/-- **The lifts next to a lifted disc are one over each disc next to its disc.** -/
theorem bijOn_neighbours (hp : IsCoveringMap p) (u : P.LiftedFace p) :
    BijOn (fun v : P.LiftedFace p => v.1.1) {v | (P.faceGraph p).Adj u v}
      {g | P.colour u.1.1 ≠ P.colour g ∧ (P.face u.1.1 ∩ P.face g).Nonempty} := by
  refine ⟨fun v ⟨hne, w, hwu, hwv⟩ => ⟨hne, p w, u.mem_face hwu, v.mem_face hwv⟩,
    fun v hv v' hv' hfv => ?_, ?_⟩
  · obtain ⟨w, hwu, hwv'⟩ := hv'.2
    obtain ⟨β, -, hβ, -, hβ'⟩ := exists_arc hp hv
    obtain ⟨x, hx⟩ : p w ∈ range (p ∘ β) :=
      hβ'.symm ▸ ⟨u.mem_face hwu, (show v.1.1 = v'.1.1 from hfv).symm ▸ v'.mem_face hwv'⟩
    have hxm : β x ∈ u.1.2 ∩ v.1.2 := hβ ▸ mem_range_self x
    exact eq_of_mem hfv ((u.bijOn hp).injOn hxm.1 hwu hx ▸ hxm.2) hwv'
  · rintro g ⟨hne, x, hxu, hxg⟩
    obtain ⟨w, hwu, rfl⟩ := (u.bijOn hp).surjOn hxu
    exact ⟨P.liftedFace g w hxg, ⟨hne, w, hwu, P.mem_liftedFace hxg⟩, rfl⟩

/-- A shaded lifted disc has three neighbours. -/
theorem ncard_neighbours (hp : IsCoveringMap p) {u : P.LiftedFace p}
    (hu : P.colour u.1.1 = true) : {v | (P.faceGraph p).Adj u v}.ncard = 3 := by
  have h := u.bijOn_neighbours hp
  rw [← h.injOn.ncard_image, h.image_eq, ← P.ncard_shaded _ hu]
  congr 1
  ext g
  simp [hu]

/-- Lifted discs have at most two neighbours in common if the discs below them have. -/
theorem encard_common_le (hp : IsCoveringMap p) {u v : P.LiftedFace p} (huv : u ≠ v)
    (h2 : u.1.1 ≠ v.1.1 → {g | P.colour u.1.1 ≠ P.colour g ∧
      (P.face u.1.1 ∩ P.face g).Nonempty ∧ (P.face v.1.1 ∩ P.face g).Nonempty}.ncard ≤ 2) :
    {a | (P.faceGraph p).Adj u a ∧ (P.faceGraph p).Adj v a}.encard ≤ 2 := by
  have := P.finite_face
  set S := {a | (P.faceGraph p).Adj u a ∧ (P.faceGraph p).Adj v a}
  rcases eq_or_ne u.1.1 v.1.1 with he | hne
  · rw [show S = ∅ from eq_empty_iff_forall_notMem.2 fun a ha =>
      huv ((bijOn_neighbours hp a).injOn ha.1.symm ha.2.symm he), encard_empty]
    exact zero_le
  set T := {g | P.colour u.1.1 ≠ P.colour g ∧ (P.face u.1.1 ∩ P.face g).Nonempty ∧
    (P.face v.1.1 ∩ P.face g).Nonempty}
  calc S.encard ≤ T.encard := encard_le_encard_of_injOn
        (fun a ha => ⟨ha.1.1, ((bijOn_neighbours hp u).mapsTo ha.1).2,
          ((bijOn_neighbours hp v).mapsTo ha.2).2⟩)
        ((bijOn_neighbours hp u).injOn.mono fun a ha => ha.1)
    _ = T.ncard := ((toFinite T).cast_ncard_eq).symm
    _ ≤ 2 := by exact_mod_cast h2 hne

/-- A deck transformation moves a lifted disc to one over the same disc. -/
instance : MulAction (Port.deckTransformations p) (P.LiftedFace p) where
  smul δ u := ⟨(u.1.1, (fun w => δ • w) '' u.1.2), by
    obtain ⟨w, hw, h⟩ := u.2
    refine ⟨δ • w, show p (δ.1 w) ∈ P.face u.1.1 by rwa [δ.2 w], ?_⟩
    show δ.1 '' u.1.2 = connectedComponentIn (p ⁻¹' P.face u.1.1) (δ.1 w)
    have hpre : δ.1 '' (p ⁻¹' P.face u.1.1) = p ⁻¹' P.face u.1.1 := by
      refine Subset.antisymm ?_ fun y hy => ⟨δ.1.symm y, ?_, δ.1.apply_symm_apply y⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact show p (δ.1 y) ∈ P.face u.1.1 by rw [δ.2 y]; exact hy
      · show p (δ.1.symm y) ∈ P.face u.1.1
        rw [← δ.2 (δ.1.symm y), δ.1.apply_symm_apply]
        exact hy
    rw [h, δ.1.image_connectedComponentIn (show w ∈ p ⁻¹' P.face u.1.1 from hw), hpre]⟩
  one_smul u := Subtype.ext (Prod.ext rfl (image_id' u.1.2))
  mul_smul δ ε u := Subtype.ext (Prod.ext rfl (image_comp δ.1 ε.1 u.1.2))

/-- A moved lifted disc lies over the same disc. -/
@[simp] theorem smul_fst (δ : Port.deckTransformations p) (u : P.LiftedFace p) :
    (δ • u).1.1 = u.1.1 :=
  rfl

/-- The points of a moved lifted disc. -/
theorem smul_snd (δ : Port.deckTransformations p) (u : P.LiftedFace p) :
    (δ • u).1.2 = (fun w => δ • w) '' u.1.2 :=
  rfl

/-- Only the identity keeps a lifted disc. -/
theorem eq_one_of_smul_eq [PreconnectedSpace W] (hp : IsCoveringMap p)
    {δ : Port.deckTransformations p} {u : P.LiftedFace p} (h : δ • u = u) : δ = 1 := by
  obtain ⟨w, hw⟩ := u.isConnected.nonempty
  have hδw : δ.1 w ∈ u.1.2 := by
    have := mem_image_of_mem (fun w => δ • w) hw
    rwa [← smul_snd, h] at this
  exact Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq δ.1.continuous continuous_id
    (funext δ.2) w ((u.bijOn hp).injOn hδw hw (δ.2 w)))))

/-- Deck transformations of a simply connected covering carry any lift of a disc to any other. -/
theorem exists_smul_eq [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    (hp : IsCoveringMap p) {u v : P.LiftedFace p} (h : u.1.1 = v.1.1) :
    ∃ δ : Port.deckTransformations p, δ • u = v := by
  obtain ⟨w, hw⟩ := u.isConnected.nonempty
  obtain ⟨w', hw', hpw⟩ := (v.bijOn hp).surjOn (h ▸ u.mem_face hw)
  obtain ⟨δ, hδ⟩ := Port.exists_deckTransformation_apply_eq hp hpw
  exact ⟨δ, eq_of_mem (w := w') h (by rw [smul_snd]; exact ⟨w, hw, hδ⟩) hw'⟩

end LiftedFace

variable (P) in
/-- **The graph of lifted discs is medial.** -/
theorem isMedialGraph_faceGraph [PreconnectedSpace W] (hp : IsCoveringMap p) :
    IsMedialGraph (Port.deckTransformations p) (P.faceGraph p) (LiftedFace.colour P) where
  invariant δ u v h := by
    obtain ⟨w, hwu, hwv⟩ := h.2
    refine ⟨h.1, δ • w, ?_, ?_⟩ <;> rw [LiftedFace.smul_snd]
    exacts [mem_image_of_mem _ hwu, mem_image_of_mem _ hwv]
  colour_smul _ _ := rfl
  colour_ne _ _ h := h.1
  eq_one_of_smul_eq _ _ h := LiftedFace.eq_one_of_smul_eq hp h
  ncard_neighbours _ hv := LiftedFace.ncard_neighbours hp hv
  ncard_common a c hac ha hc := by
    have hset : {v | (P.faceGraph p).Adj v a ∧ (P.faceGraph p).Adj v c} =
        {v | (P.faceGraph p).Adj a v ∧ (P.faceGraph p).Adj c v} := by
      ext v
      simp only [mem_ofPred_eq, SimpleGraph.adj_comm]
    rw [hset]
    refine LiftedFace.encard_common_le hp hac fun hne => ?_
    refine (ncard_le_ncard ?_ (by have := P.finite_face; exact toFinite _)).trans
      (P.ncard_plain _ _ hne ha hc)
    rintro f ⟨hf, h1, h2⟩
    exact ⟨Bool.eq_true_of_not_eq_false fun e => hf (ha.trans e.symm), inter_comm _ _ ▸ h1,
      inter_comm _ _ ▸ h2⟩

variable (P) in
/-- **Two shaded lifted discs have at most two neighbours in common.** -/
theorem encard_common_shaded (hp : IsCoveringMap p) {u v : P.LiftedFace p} (huv : u ≠ v)
    (hu : LiftedFace.colour P u = true) (hv : LiftedFace.colour P v = true) :
    {a | (P.faceGraph p).Adj u a ∧ (P.faceGraph p).Adj v a}.encard ≤ 2 := by
  refine LiftedFace.encard_common_le hp huv fun hne => ?_
  refine (ncard_le_ncard ?_ (by have := P.finite_face; exact toFinite _)).trans
    (P.ncard_shaded_pair _ _ hne hu hv)
  rintro g ⟨hg, h1, h2⟩
  exact ⟨eq_false_of_ne_true fun e => hg (hu.trans e.symm), h1, h2⟩

variable (P) in
/-- The points over a colour are those of the lifted discs of that colour. -/
theorem preimage_colourSet (b : Bool) :
    p ⁻¹' P.colourSet b = ⋃ u ∈ {u : P.LiftedFace p | P.colour u.1.1 = b}, u.1.2 := by
  ext w
  simp only [mem_preimage, mem_colourSet, mem_iUnion₂, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨f, hf, hw⟩ => ⟨P.liftedFace f w hw, hf, P.mem_liftedFace hw⟩,
    fun ⟨u, hu, hw⟩ => ⟨u.1.1, hu, u.mem_face hw⟩⟩

variable (P) in
/-- **Lifted discs are locally finite.** -/
theorem locallyFinite_liftedFace [T2Space N] (hp : IsCoveringMap p) :
    LocallyFinite fun u : P.LiftedFace p => u.1.2 := by
  intro w
  have := P.finite_face
  obtain ⟨φ, hwφ, hφ⟩ := hp.isLocalHomeomorph w
  have key : ∀ f : P.Face, ∃ V ∈ 𝓝 w,
      {u : P.LiftedFace p | u.1.1 = f ∧ (u.1.2 ∩ V).Nonempty}.Subsingleton := fun f => by
    by_cases hf : p w ∈ P.face f
    · set u₀ := P.liftedFace f w hf
      obtain ⟨L, hL, hLr, hpL, hpLr⟩ := u₀.exists_disc hp
      obtain ⟨z, hz⟩ : w ∈ range L := hLr.symm ▸ P.mem_liftedFace hf
      -- near `z` the lift stays in the chart, so near `w` nothing else lies over the disc
      obtain ⟨U, hU, hUpre⟩ :=
        hpL.isInducing.isOpen_iff.1 (φ.open_source.preimage hL.continuous)
      refine ⟨φ.source ∩ p ⁻¹' U, Filter.inter_mem (φ.open_source.mem_nhds hwφ)
        ((hU.preimage hp.continuous).mem_nhds ?_), ?_⟩
      · have : z ∈ (p ∘ L) ⁻¹' U := hUpre ▸ show L z ∈ φ.source from hz ▸ hwφ
        rw [← hz]
        exact this
      have hall : ∀ u : P.LiftedFace p, u.1.1 = f → (u.1.2 ∩ (φ.source ∩ p ⁻¹' U)).Nonempty →
          u = u₀ := fun u hu ⟨y, hyu, hyφ, hyU⟩ => by
        obtain ⟨x, hx⟩ : p y ∈ range (p ∘ L) :=
          hpLr.symm ▸ (show p y ∈ P.face f from hu ▸ u.mem_face hyu)
        have hxφ : L x ∈ φ.source := by
          have : x ∈ (p ∘ L) ⁻¹' U := by rw [mem_preimage, hx]; exact hyU
          exact (hUpre ▸ this :)
        have hxy : L x = y := φ.injOn hxφ hyφ (by rw [← hφ]; exact hx)
        exact LiftedFace.eq_of_mem hu hyu (hxy ▸ hLr ▸ mem_range_self x)
      exact fun u hu v hv => (hall u hu.1 hu.2).trans (hall v hv.1 hv.2).symm
    · refine ⟨p ⁻¹' (P.face f)ᶜ,
        ((P.isClosed_face f).isOpen_compl.preimage hp.continuous).mem_nhds hf, ?_⟩
      rintro u ⟨rfl, y, hyu, hy⟩
      exact absurd (u.mem_face hyu) hy
  choose V hV hsub using key
  refine ⟨⋂ f, V f, Filter.iInter_mem.2 hV, ?_⟩
  refine (finite_iUnion fun f => (hsub f).finite).subset fun u hu => mem_iUnion.2 ⟨u.1.1, rfl, ?_⟩
  exact hu.mono (inter_subset_inter_right _ (iInter_subset _ _))

variable (P) in
/-- **The four lifted discs round a lifted square make a square of the graph.** -/
theorem exists_lifted_square_faces [T2Space N] {Q : I × I → W}
    (hQ : Continuous Q) (hq : IsEmbedding (p ∘ Q)) (hb : range (p ∘ Q) ⊆ boundary 3 N)
    (hs : ∀ s, ((∃ f, P.colour f = true ∧ p (Q s) ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
      ((∃ f, P.colour f = false ∧ p (Q s) ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1)) :
    ∃ v v' a c : P.LiftedFace p, P.colour v.1.1 = true ∧ P.colour v'.1.1 = true ∧
      P.colour a.1.1 = false ∧ P.colour c.1.1 = false ∧ v ≠ v' ∧ a ≠ c ∧
      (P.faceGraph p).Adj v a ∧ (P.faceGraph p).Adj v c ∧
      (P.faceGraph p).Adj v' a ∧ (P.faceGraph p).Adj v' c ∧
      (∀ t, Q (0, t) ∈ v.1.2) ∧ (∀ t, Q (1, t) ∈ v'.1.2) ∧
      (∀ t, Q (t, 0) ∈ a.1.2) ∧ ∀ t, Q (t, 1) ∈ c.1.2 := by
  obtain ⟨f, f', g, g', hf, hf', hg, hg', hne, hne', hL, hR, hB, hT⟩ :=
    P.exists_square_faces hq hb hs
  have hside : ∀ (h : P.Face) (γ : I → I × I), Continuous γ →
      (∀ t, p (Q (γ t)) ∈ P.face h) →
      ∃ u : P.LiftedFace p, u.1.1 = h ∧ ∀ t, Q (γ t) ∈ u.1.2 := fun h γ hγ hh =>
    ⟨P.liftedFace h (Q (γ 0)) (hh 0), rfl, fun t =>
      (isPreconnected_range (hQ.comp hγ)).subset_connectedComponentIn ⟨0, rfl⟩
        (range_subset_iff.2 hh) (mem_range_self t)⟩
  obtain ⟨v, hv, hvQ⟩ := hside f (fun t => (0, t)) (by fun_prop) hL
  obtain ⟨v', hv', hv'Q⟩ := hside f' (fun t => (1, t)) (by fun_prop) hR
  obtain ⟨a, ha, haQ⟩ := hside g (fun t => (t, 0)) (by fun_prop) hB
  obtain ⟨c, hc, hcQ⟩ := hside g' (fun t => (t, 1)) (by fun_prop) hT
  subst hv hv' ha hc
  exact ⟨v, v', a, c, hf, hf', hg, hg', fun e => hne (congrArg (fun u => u.1.1) e),
    fun e => hne' (congrArg (fun u => u.1.1) e),
    ⟨by simp [hf, hg], _, hvQ 0, haQ 0⟩, ⟨by simp [hf, hg'], _, hvQ 1, hcQ 0⟩,
    ⟨by simp [hf', hg], _, hv'Q 0, haQ 1⟩, ⟨by simp [hf', hg'], _, hv'Q 1, hcQ 1⟩,
    hvQ, hv'Q, haQ, hcQ⟩

/-- A map of the square lifts through every point over it. -/
theorem exists_lift_square (hp : IsCoveringMap p) {q : I × I → N} (hq : Continuous q) {w : W}
    (hw : p w ∈ range q) : ∃ Q : C(I × I, W), p ∘ Q = q ∧ w ∈ range Q := by
  obtain ⟨s, hs⟩ := hw
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  obtain ⟨Q, ⟨hQs, hpQ⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨q, hq⟩ s w hs.symm
  exact ⟨Q, hpQ, s, hQs⟩

end Manifold3.ColourPattern

end
