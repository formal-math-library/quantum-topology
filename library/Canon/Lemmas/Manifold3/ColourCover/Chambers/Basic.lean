/-
The chambers over a colour cover.
-/
import Canon.Lemmas.Manifold3.ColourCover.Cover
import Canon.Lemmas.Manifold3.ColourCover.Lifted
import Canon.Lemmas.Topology.MirrorDevelopment

/-!
# The chambers over a colour cover

Let a covering space of a manifold with a colour pattern be given.  The development along the
lifted discs has a chamber for each element of the Coxeter group of the graph of lifted discs; it
maps onto the colour cover by the parities of the element, and the kernel of the parities in the
extension by the deck group is the group of this map.

## Main definitions

* `Manifold3.ColourPattern.Chambers`: the development;
* `Manifold3.ColourPattern.toCover`: the map to the colour cover;
* `Manifold3.ColourPattern.Even`: the even elements of the extension.

## Main results

* `Manifold3.ColourPattern.isQuotientCoveringMap_toCover`: the development covers the colour
  cover with the even elements as its group.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open Set Topology TopManifold CoxeterExtension

namespace Manifold3.ColourPattern

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] (P : ColourPattern N) (p : W → N)

/-- The graph of lifted discs is invariant under deck transformations. -/
theorem isInvariant_faceGraph :
    IsInvariant (Port.deckTransformations p) (P.faceGraph p) := by
  intro δ u v h
  obtain ⟨w, hwu, hwv⟩ := h.2
  refine ⟨h.1, δ • w, ?_, ?_⟩ <;> rw [LiftedFace.smul_snd]
  exacts [mem_image_of_mem _ hwu, mem_image_of_mem _ hwv]

/-- The colour of a lifted disc is kept. -/
theorem colour_smul_liftedFace (δ : Port.deckTransformations p) (u : P.LiftedFace p) :
    LiftedFace.colour P (δ • u) = LiftedFace.colour P u := rfl

/-- The lifted discs as mirrors. -/
abbrev mirrors (u : P.LiftedFace p) : Set W := u.1.2

/-- The chambers: the development along the lifted discs. -/
abbrev Chambers : Type := MirrorSpace (P.faceGraph p) (P.mirrors p)

/-- The copy of a point in a chamber. -/
abbrev chamber (d : (P.faceGraph p).coxeterMatrix.Group) (w : W) : P.Chambers p :=
  Development.cell d w

/-- The extension of the Coxeter group of the lifted discs by the deck group. -/
abbrev Symmetry : Type := Ext (P.isInvariant_faceGraph p)

variable {P p}

/-- Deck transformations keep the discs through a point. -/
theorem smul_mem_mirrorsAt (δ : Port.deckTransformations p) {w : W} {u : P.LiftedFace p}
    (h : u ∈ mirrorsAt (P.mirrors p) w) : δ • u ∈ mirrorsAt (P.mirrors p) (δ • w) :=
  mem_image_of_mem (fun w => δ • w) h

/-- Two discs through a point are adjacent. -/
theorem adj_of_mem (u v : P.LiftedFace p) (w : W) (hne : u ≠ v) (hu : w ∈ P.mirrors p u)
    (hv : w ∈ P.mirrors p v) : (P.faceGraph p).Adj u v :=
  ⟨fun h => hne (LiftedFace.eq_of_mem_of_colour h hu hv), w, hu, hv⟩

/-- Adjacent lifted discs have different colours. -/
theorem colour_ne_of_adj (u v : P.LiftedFace p) (h : (P.faceGraph p).Adj u v) :
    LiftedFace.colour P u ≠ LiftedFace.colour P v := h.1

/-- The deck group acts by homeomorphisms. -/
instance : ContinuousConstSMul (Port.deckTransformations p) W := ⟨fun δ => δ.1.continuous⟩

/-- The action of the extension on the chambers. -/
instance : MulAction (P.Symmetry p) (P.Chambers p) :=
  MulAction.compHom _ (MirrorSpace.actHom (P.isInvariant_faceGraph p) smul_mem_mirrorsAt)

/-- The action on a point of a chamber. -/
theorem smul_chamber (z : P.Symmetry p) (d : (P.faceGraph p).coxeterMatrix.Group) (w : W) :
    z • P.chamber p d w =
      P.chamber p (z.left * autHom (P.isInvariant_faceGraph p) z.right d) (z.right • w) := rfl

/-- The extension acts by homeomorphisms. -/
instance : ContinuousConstSMul (P.Symmetry p) (P.Chambers p) :=
  ⟨fun z => MirrorSpace.continuous_actHom _ _ z⟩

variable (P p)

/-- The even elements of the extension. -/
abbrev Even : Subgroup (P.Symmetry p) :=
  (colourHom (P.isInvariant_faceGraph p) (LiftedFace.colour P) (P.colour_smul_liftedFace p)).ker

/-- The copy of the manifold that a chamber lies over. -/
def parity (d : (P.faceGraph p).coxeterMatrix.Group) (b : Bool) : Bool :=
  decide ((P.faceGraph p).colourSign (LiftedFace.colour P) b d = -1)

variable {P p}

/-- Two elements have one parity of a colour exactly when their signs agree. -/
theorem parity_eq_iff {d d' : (P.faceGraph p).coxeterMatrix.Group} {b : Bool} :
    P.parity p d b = P.parity p d' b ↔
      (P.faceGraph p).colourSign (LiftedFace.colour P) b d =
        (P.faceGraph p).colourSign (LiftedFace.colour P) b d' := by
  rw [parity, parity, decide_eq_decide]
  rcases Int.units_eq_one_or ((P.faceGraph p).colourSign (LiftedFace.colour P) b d) with h | h <;>
    rcases Int.units_eq_one_or ((P.faceGraph p).colourSign (LiftedFace.colour P) b d') with h' | h' <;>
    simp [h, h']

/-- The trivial element lies over the copy without signs. -/
theorem parity_one : P.parity p 1 = fun _ => false := by
  funext b
  simp [parity]

/-- The sign of a colour is one off that colour. -/
theorem colourSign_eq_one_of_mem_setGroup {w : W} {b : Bool} (hb : p w ∉ P.colourSet b)
    {k : (P.faceGraph p).coxeterMatrix.Group}
    (hk : k ∈ setGroup (P.faceGraph p) (mirrorsAt (P.mirrors p) w)) :
    (P.faceGraph p).colourSign (LiftedFace.colour P) b k = 1 := by
  induction hk using Subgroup.closure_induction with
  | one => exact map_one _
  | mem k hk =>
    obtain ⟨u, hu, rfl⟩ := hk
    rw [SimpleGraph.colourSign, SimpleGraph.coxeterLift_simple, if_neg]
    exact fun h => hb (P.mem_colourSet.2 ⟨u.1.1, h, u.mem_face hu⟩)
  | mul a c _ _ ha hc => rw [map_mul, ha, hc, one_mul]
  | inv a _ ha => rw [map_inv, ha, inv_one]

variable (P p)

/-- The map to the colour cover. -/
def toCover : P.Chambers p → P.Cover :=
  Quotient.lift (fun q => Cover.mk P (p q.2) (P.parity p q.1))
    fun (a c : (P.faceGraph p).coxeterMatrix.Group × W)
      (h : a.2 = c.2 ∧ a.1⁻¹ * c.1 ∈ setGroup _ (mirrorsAt (P.mirrors p) a.2)) =>
      P.mk_eq_mk_iff.2 ⟨congrArg p h.1, fun b hb => parity_eq_iff.2 <| by
        have := colourSign_eq_one_of_mem_setGroup hb h.2
        rwa [map_mul, map_inv, inv_mul_eq_one] at this⟩

variable {P p}

/-- The map to the colour cover on a chamber. -/
@[simp] theorem toCover_chamber (d : (P.faceGraph p).coxeterMatrix.Group) (w : W) :
    P.toCover p (P.chamber p d w) = Cover.mk P (p w) (P.parity p d) := rfl

/-- A deck transformation keeps the signs. -/
theorem colourSign_autHom (δ : Port.deckTransformations p) (b : Bool)
    (d : (P.faceGraph p).coxeterMatrix.Group) :
    (P.faceGraph p).colourSign (LiftedFace.colour P) b (autHom (P.isInvariant_faceGraph p) δ d) =
      (P.faceGraph p).colourSign (LiftedFace.colour P) b d :=
  DFunLike.congr_fun (f := ((P.faceGraph p).colourSign (LiftedFace.colour P) b).comp
    (autHom (P.isInvariant_faceGraph p) δ).toMonoidHom)
    (g := (P.faceGraph p).colourSign (LiftedFace.colour P) b)
    ((P.faceGraph p).coxeterMatrix.toCoxeterSystem.ext_simple fun u => by
      simp [SimpleGraph.colourSign, colour_smul_liftedFace]
      congr) d

/-- An element is even when its Coxeter part has all signs one. -/
theorem mem_Even_iff {z : P.Symmetry p} :
    z ∈ P.Even p ↔ ∀ b, (P.faceGraph p).colourSign (LiftedFace.colour P) b z.left = 1 := by
  rw [MonoidHom.mem_ker, funext_iff]
  simp [colourHom_apply]

/-- Any signs of the colours present at a point are those of an element of its group. -/
theorem exists_mem_setGroup_colourSign {w : W} (ε : Bool → ℤˣ)
    (hε : ∀ b, p w ∉ P.colourSet b → ε b = 1) :
    ∃ k ∈ setGroup (P.faceGraph p) (mirrorsAt (P.mirrors p) w),
      ∀ b, (P.faceGraph p).colourSign (LiftedFace.colour P) b k = ε b := by
  have key : ∀ b₀, ∃ k ∈ setGroup (P.faceGraph p) (mirrorsAt (P.mirrors p) w),
      ∀ b, (P.faceGraph p).colourSign (LiftedFace.colour P) b k = if b = b₀ then ε b else 1 := by
    intro b₀
    rcases Int.units_eq_one_or (ε b₀) with h | h
    · exact ⟨1, one_mem _, fun b => by split_ifs with hb <;> simp [hb, h]⟩
    · obtain ⟨f, hf, hw⟩ := P.mem_colourSet.1 (not_not.1 fun hn => by simp [hε b₀ hn] at h :
        p w ∈ P.colourSet b₀)
      refine ⟨_, simple_mem_setGroup _
        (show P.liftedFace f w hw ∈ mirrorsAt (P.mirrors p) w from P.mem_liftedFace hw),
        fun b => ?_⟩
      rw [SimpleGraph.colourSign, SimpleGraph.coxeterLift_simple,
        show LiftedFace.colour P (P.liftedFace f w hw) = b₀ from hf]
      by_cases hb : b = b₀
      · subst hb; simp [h]
      · simp [hb, Ne.symm hb]
  obtain ⟨k, hk, hkb⟩ := key true
  obtain ⟨l, hl, hlb⟩ := key false
  exact ⟨k * l, mul_mem hk hl, fun b => by rw [map_mul, hkb, hlb]; cases b <;> simp⟩

/-- Every copy is the parity of an element when both colours occur. -/
theorem exists_parity_eq (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b)
    (c : Bool → Bool) : ∃ d, P.parity p d = c := by
  have hu : ∀ b, ∃ u : P.LiftedFace p, LiftedFace.colour P u = b := fun b => by
    obtain ⟨f, hf⟩ := hcol b
    obtain ⟨e, -, he⟩ := P.exists_disc f
    obtain ⟨w, hw⟩ := hps (e ⟨0, by simp⟩)
    exact ⟨P.liftedFace f w (hw ▸ he ▸ mem_range_self _), hf⟩
  choose u hu using hu
  let s : Bool → (P.faceGraph p).coxeterMatrix.Group := fun b =>
    if c b then (P.faceGraph p).coxeterMatrix.toCoxeterSystem.simple (u b) else 1
  refine ⟨s true * s false, funext fun b => ?_⟩
  have h : ∀ b', (P.faceGraph p).colourSign (LiftedFace.colour P) b (s b') =
      if c b' ∧ b' = b then -1 else 1 := fun b' => by
    by_cases hc : c b'
    · simp [s, hc, SimpleGraph.colourSign, hu]
    · simp [s, hc]
  rw [parity, map_mul, h, h]
  cases b <;> cases ht : c true <;> cases hf : c false <;> simp

/-- The map to the colour cover is continuous. -/
theorem continuous_toCover (hp : IsCoveringMap p) : Continuous (P.toCover p) :=
  MirrorSpace.continuous_iff.2 fun d =>
    P.continuous_mk.comp (hp.continuous.prodMk (continuous_const (y := P.parity p d)))

/-- The map to the colour cover is onto. -/
theorem surjective_toCover (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b) :
    Function.Surjective (P.toCover p) := fun q => by
  obtain ⟨x, c, rfl⟩ := P.exists_mk q
  obtain ⟨d, rfl⟩ := exists_parity_eq hps hcol c
  obtain ⟨w, rfl⟩ := hps x
  exact ⟨P.chamber p d w, rfl⟩

/-- The map to the colour cover is a quotient map. -/
theorem isQuotientMap_toCover (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hcol : ∀ b, ∃ f, P.colour f = b) : IsQuotientMap (P.toCover p) := by
  refine (isQuotientMap_iff _).2 ⟨isCoinducing_iff.2 fun s =>
    ⟨fun hs => ?_, fun hs => hs.preimage (continuous_toCover hp)⟩, surjective_toCover hps hcol⟩
  refine (isQuotientMap_quot_mk (r := P.glueSetoid.r)).isOpen_preimage.1 ?_
  rw [isOpen_prod_iff]
  intro x c hx
  obtain ⟨d, rfl⟩ := exists_parity_eq hps hcol c
  refine ⟨p '' ((fun w => P.chamber p d w) ⁻¹' (P.toCover p ⁻¹' s)), {P.parity p d},
    hp.isOpenMap _ (MirrorSpace.isOpen_iff.1 hs d), isOpen_discrete _, ?_, rfl, ?_⟩
  · obtain ⟨w, rfl⟩ := hps x
    exact ⟨w, hx, rfl⟩
  · rintro ⟨y, c'⟩ ⟨⟨w, hw, rfl⟩, rfl⟩
    exact hw

/-- The points over a point of the colour cover are an orbit of the even elements. -/
theorem toCover_eq_iff [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    (hp : IsCoveringMap p) {a c : P.Chambers p} :
    P.toCover p a = P.toCover p c ↔ a ∈ MulAction.orbit (P.Even p) c := by
  obtain ⟨d, w, rfl⟩ := MirrorSpace.exists_cell a
  obtain ⟨d', w', rfl⟩ := MirrorSpace.exists_cell c
  constructor
  · intro h
    obtain ⟨hpw, hpar⟩ := P.mk_eq_mk_iff.1 h
    obtain ⟨δ, hδ⟩ := Port.exists_deckTransformation_apply_eq hp hpw
    obtain ⟨k, hk, hkb⟩ := exists_mem_setGroup_colourSign (P := P) (p := p) (w := w)
      (fun b => (P.faceGraph p).colourSign (LiftedFace.colour P) b d *
        (P.faceGraph p).colourSign (LiftedFace.colour P) b d')
      fun b hb => by rw [parity_eq_iff.1 (hpar b hb), Int.units_mul_self]
    refine ⟨⟨⟨d * k * (autHom (P.isInvariant_faceGraph p) δ d')⁻¹, δ⟩, mem_Even_iff.2 fun b => ?_⟩,
      ?_⟩
    · rw [map_mul, map_mul, map_inv, colourSign_autHom, hkb, ← mul_assoc, Int.units_mul_self,
        one_mul, mul_inv_cancel]
    · refine (Development.cell_eq_cell.2 ⟨hδ, ?_⟩)
      rw [inv_mul_cancel_right, mul_inv_rev, inv_mul_cancel_right, hδ]
      exact inv_mem hk
  · rintro ⟨⟨z, hz⟩, hzc⟩
    rw [← hzc]
    refine (P.mk_eq_mk_iff (c := P.parity p _) (d := P.parity p d')).2
      ⟨z.right.2 w', fun b _ => parity_eq_iff.2 ?_⟩
    rw [map_mul, colourSign_autHom, mem_Even_iff.1 hz, one_mul]

/-- Lifted discs are closed. -/
theorem isClosed_mirrors [T2Space W] (hp : IsCoveringMap p) (u : P.LiftedFace p) :
    IsClosed (P.mirrors p u) :=
  (u.isCompact hp).isClosed

/-- A point has a neighbourhood in which no further disc occurs and whose translates are apart. -/
theorem exists_small_nhd [T2Space N] [T2Space W] [PreconnectedSpace W] (hp : IsCoveringMap p)
    (w : W) :
    ∃ O, IsOpen O ∧ w ∈ O ∧ InjOn p O ∧
      (∀ x ∈ O, mirrorsAt (P.mirrors p) x ⊆ mirrorsAt (P.mirrors p) w) ∧
      ∀ δ : Port.deckTransformations p, ∀ x ∈ O, δ • x ∈ O → δ = 1 := by
  obtain ⟨φ, hwφ, hφ⟩ := hp.isLocalHomeomorph w
  obtain ⟨O, hO, hwO, hOA⟩ := MirrorSpace.exists_isOpen_mirrorsAt_subset
    (isClosed_mirrors hp) (P.locallyFinite_liftedFace hp) w
  have hinj : InjOn p (φ.source ∩ O) := fun x hx y hy h =>
    φ.injOn hx.1 hy.1 (by rwa [← hφ])
  refine ⟨φ.source ∩ O, φ.open_source.inter hO, ⟨hwφ, hwO⟩, hinj, fun x hx => hOA x hx.2,
    fun δ x hx hδx => ?_⟩
  exact Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq δ.1.continuous continuous_id
    (funext δ.2) x (hinj hδx hx (δ.2 x)))))

/-- **The chambers cover the colour cover, with the even elements as group.** -/
theorem isQuotientCoveringMap_toCover [T2Space N] [T2Space W] [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W] (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hcol : ∀ b, ∃ f, P.colour f = b) : IsQuotientCoveringMap (P.toCover p) (P.Even p) where
  toIsQuotientMap := isQuotientMap_toCover hp hps hcol
  toContinuousConstSMul := ⟨fun z => continuous_const_smul (T := P.Chambers p) (z : P.Symmetry p)⟩
  apply_eq_iff_mem_orbit := toCover_eq_iff hp
  disjoint e := by
    obtain ⟨d, w, rfl⟩ := MirrorSpace.exists_cell e
    obtain ⟨O, hO, hwO, -, hOA, hOG⟩ := exists_small_nhd (P := P) hp w
    refine ⟨{u | ∃ k ∈ setGroup (P.faceGraph p) (mirrorsAt (P.mirrors p) w), ∃ x ∈ O,
      P.chamber p (d * k) x = u}, (MirrorSpace.isOpen_sheet hO hOA d).mem_nhds
        ⟨1, one_mem _, w, hwO, by rw [mul_one]⟩, ?_⟩
    rintro z ⟨_, ⟨_, ⟨k, hk, x, hx, rfl⟩, rfl⟩, k', hk', y, hy, he⟩
    exact Subtype.ext (MirrorSpace.eq_one_of_smul_sheet adj_of_mem _ smul_mem_mirrorsAt
      colour_ne_of_adj (P.colour_smul_liftedFace p) hOA hOG z.2 hk hk' hx hy he.symm)

end Manifold3.ColourPattern

end
