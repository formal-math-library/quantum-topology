import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Reduction
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Regluing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Undotted

/-!
# Cobordisms seen from their boundary curves

Forgetting the vertical segments makes a cobordism between smoothings one from the circles that its
boundary curves form to nothing. Local pictures are carried along, so this descends modulo local
relations, and Khovanov's TQFT then bounds the torsion of the morphisms between smoothings with
ends: a surface of genus zero without closed components is killed by no scalar but zero.
-/

set_option synthInstance.maxSize 1024

namespace Canon.BarNatan

open ComponentData Sum Cobordism

variable {n : ℕ} {S T : Smoothing n}

/-- The boundary curves of the cobordisms from `S` to `T`: the circles of both and the closed
curves of their arcs. -/
abbrev BoundaryCurve (S T : Smoothing n) : Type :=
  S.Circle ⊕ (T.Circle ⊕
    {c : Finset (Fin n) // c ∈ Finset.univ.image (closureUnder S.arc T.arc)})

/-- The curve through a label, as a label of a cobordism from the curves to nothing. -/
def curveLabel (a : Atom S T) :
    Atom (Smoothing.ofCircles (BoundaryCurve S T)) Smoothing.empty :=
  inl (Sum.map id (Sum.map id fun i =>
    ⟨closureUnder S.arc T.arc i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) a)

theorem exists_curveLabel_eq : ∀ c : BoundaryCurve S T, ∃ a, curveLabel a = inl c := by
  rintro (c | c | ⟨c, hc⟩)
  · exact ⟨inl c, rfl⟩
  · exact ⟨inr (inl c), rfl⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨inr (inr i), rfl⟩

/-- A component contains the curves of its labels whole. -/
theorem ComponentData.IsSurface.mem_of_curveLabel_eq {p : ComponentData (Atom S T)}
    (hp : p.IsSurface) {a b : Atom S T} (h : curveLabel a = curveLabel b)
    (ha : a ∈ p.boundary) : b ∈ p.boundary := by
  rcases a with a | a | i <;> rcases b with b | b | j <;> simp [curveLabel] at h
  · exact h ▸ ha
  · exact h ▸ ha
  have hij : j ∈ closureUnder S.arc T.arc i := by
    rw [h, mem_closureUnder_iff S.arc.injective T.arc.injective]
  rw [mem_closureUnder_iff S.arc.injective T.arc.injective] at hij
  suffices i ∈ walls p ↔ j ∈ walls p from mem_walls.1 (this.1 (mem_walls.2 ha))
  have hclosed := hp.1
  clear h ha
  induction hij with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact ⟨fun hx => (hclosed x hx).1, fun hy => by simpa [S.arc_arc] using (hclosed _ hy).1⟩
    · exact ⟨fun hx => (hclosed x hx).2, fun hy => by simpa [T.arc_arc] using (hclosed _ hy).2⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The number of arcs of the source on a component. -/
def ComponentData.numArcs (p : ComponentData (Atom S T)) : ℕ :=
  ((walls p).filter fun i => i < S.arc i).card

/-- There are half as many arcs as vertical segments. -/
theorem ComponentData.IsSurface.two_mul_numArcs {p : ComponentData (Atom S T)}
    (hp : p.IsSurface) : 2 * p.numArcs = (walls p).card := by
  rw [numArcs, ← Finset.card_filter_add_card_filter_not (s := walls p) (fun i => i < S.arc i),
    two_mul, add_right_inj]
  refine Finset.card_nbij' S.arc S.arc ?_ ?_ (fun i _ => S.arc_arc i) fun i _ => S.arc_arc i <;>
    intro i hi <;> simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi ⊢
  · exact ⟨(hp.1 i hi.1).1, by rw [S.arc_arc]; exact hi.2.asymm⟩
  · exact ⟨(hp.1 i hi.1).1, by
      rw [S.arc_arc]; exact lt_of_le_of_ne (not_lt.1 hi.2) (S.arc_ne i)⟩

/-- A component seen from its curves: its degree becomes the Euler characteristic. -/
def ComponentData.closeUp (p : ComponentData (Atom S T)) :
    ComponentData (Atom (Smoothing.ofCircles (BoundaryCurve S T)) Smoothing.empty) :=
  ⟨p.boundary.image curveLabel, p.degree + p.numArcs, p.dots⟩

theorem ComponentData.IsSurface.card_closeUp {p : ComponentData (Atom S T)} :
    p.closeUp.boundary.card = boundaryCircles p := by
  rw [boundaryCircles_eq_card_image, closeUp, ← Finset.card_image_of_injective
      (p.boundary.image curveLabel) (f := Sum.elim (Sum.map id (Sum.map id Subtype.val))
        fun a => a.elim (fun i => i.elim0) fun i => i.elim0), Finset.image_image]
  · congr 2
    funext a
    rcases a with a | a | a <;> rfl
  · rintro (a | a | a) (b | b | b) h <;> 
      first
      | exact a.elim0
      | exact b.elim0
      | exact congrArg inl (Function.injective_id.sumMap
          (Function.injective_id.sumMap Subtype.val_injective) h)

/-- The curves that a component carries are its own. -/
theorem ComponentData.IsSurface.mem_closeUp {p : ComponentData (Atom S T)} (hp : p.IsSurface)
    (a : Atom S T) : curveLabel a ∈ p.closeUp.boundary ↔ a ∈ p.boundary := by
  simp only [closeUp, Finset.mem_image]
  exact ⟨fun ⟨b, hb, e⟩ => hp.mem_of_curveLabel_eq e hb, fun h => ⟨a, h, rfl⟩⟩

namespace Cobordism

/-- A cobordism seen from its boundary curves. -/
def closeUp (f : Cobordism S T) :
    Cobordism (Smoothing.ofCircles (BoundaryCurve S T)) Smoothing.empty where
  components := f.components.map ComponentData.closeUp
  countP_eq_one := by
    rintro (c | c | i)
    · obtain ⟨a, ha⟩ := exists_curveLabel_eq c
      rw [← ha]
      rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter, ← f.countP_eq_one a]
      exact Multiset.countP_congr rfl fun p hp => propext ((f.isSurface p hp).mem_closeUp a)
    · exact c.elim0
    · exact i.elim0
  isSurface q hq := by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨-, g, hg⟩ := f.isSurface p hp
    refine (ComponentData.isSurface_zero_iff _).2 ⟨g, ?_⟩
    have h₁ := (f.isSurface p hp).two_mul_numArcs
    have h₂ := ComponentData.IsSurface.card_closeUp (p := p)
    show p.degree + p.numArcs = _
    omega

/-- A cobordism is known from what is seen from its curves. -/
theorem closeUp_injective : Function.Injective (closeUp (S := S) (T := T)) := by
  intro f g h
  refine Cobordism.ext ?_
  have hback : ∀ f : Cobordism S T, f.components = f.closeUp.components.map fun q =>
      let p : ComponentData (Atom S T) :=
        ⟨Finset.univ.filter fun a => curveLabel a ∈ q.boundary, q.degree, q.dots⟩
      ⟨p.boundary, q.degree - p.numArcs, q.dots⟩ := by
    intro f
    conv_lhs => rw [← Multiset.map_id' f.components]
    rw [closeUp, Multiset.map_map]
    refine Multiset.map_congr rfl fun p hp => ?_
    have hb : (Finset.univ.filter fun a => curveLabel a ∈ p.closeUp.boundary) =
        p.boundary := by
      ext a
      simp [(f.isSurface p hp).mem_closeUp]
    simp only [Function.comp_apply, hb]
    refine ComponentData.ext rfl ?_ rfl
    show p.degree = p.degree + p.numArcs - p.numArcs
    omega
  rw [hback f, hback g, h]

/-- The arcs of the source, as pieces of degree one on their curves. -/
def arcPieces (S T : Smoothing n) :
    Multiset (ComponentData (Atom (Smoothing.ofCircles (BoundaryCurve S T)) Smoothing.empty)) :=
  (Finset.univ : Finset {c // c ∈ Finset.univ.image (closureUnder S.arc T.arc)}).val.map fun c =>
    ⟨{inl (inr (inr c))},
      (Finset.univ.filter fun i => i < S.arc i ∧ closureUnder S.arc T.arc i = c.1).card, 0⟩

/-- What is seen from the curves, as a glued surface. -/
theorem closeUp_components (f : Cobordism S T) :
    f.closeUp.components = amalgamate
      (f.components.map (ComponentData.map curveLabel) + arcPieces S T) := by
  classical
  set F := f.components.map (ComponentData.map (curveLabel)) with hF
  have hFone : ∀ c : BoundaryCurve S T, F.countP (fun p => inl c ∈ p.boundary) = 1 := fun c => by
    obtain ⟨a, ha⟩ := exists_curveLabel_eq c
    rw [← ha]
    rw [hF, Multiset.countP_map, ← Multiset.countP_eq_card_filter, ← f.countP_eq_one a]
    exact Multiset.countP_congr rfl fun p hp => propext ((f.isSurface p hp).mem_closeUp a)
  have hFsep : IsSeparated F := by
    rintro (c | c | i)
    exacts [(hFone c).le, c.elim0, i.elim0]
  have hE : IsSeparated (arcPieces S T) := fun a => by
    rw [arcPieces, Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def,
      Finset.card_le_one]
    intro c hc d hd
    simp only [Finset.mem_filter, Finset.mem_singleton] at hc hd
    simpa [hc.2] using hd.2
  rw [amalgamate_add, hFsep.amalgamate_eq, foldr_insertComponent_eq_map hE, closeUp, hF,
    Multiset.map_map]
  swap
  · intro q hq
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hq
    simpa [meets_iff] using hFone (inr (inr c))
  refine Multiset.map_congr rfl fun p hp => ?_
  have hsurf := f.isSurface p hp
  simp only [Function.comp_apply, arcPieces, Multiset.filter_map, meets_iff,
    Finset.mem_singleton, exists_eq_left]
  rw [← Finset.filter_val]
  set s := Finset.univ.filter fun c : {c // c ∈ Finset.univ.image (closureUnder S.arc T.arc)} =>
    (inl (inr (inr c)) : Atom (Smoothing.ofCircles (BoundaryCurve S T)) Smoothing.empty) ∈
      p.closeUp.boundary with hs
  show p.closeUp = p.map _ + (s.val.map _).sum
  refine ComponentData.ext ?_ ?_ ?_
  · ext a
    simp only [add_boundary, Finset.mem_union, mem_boundary_sum, Multiset.mem_map]
    refine ⟨.inl, ?_⟩
    rintro (h | ⟨_, ⟨c, hc, rfl⟩, ha⟩)
    · exact h
    · obtain rfl := Finset.mem_singleton.1 ha
      rw [Finset.mem_val, hs] at hc
      exact (Finset.mem_filter.1 hc).2
  · have hsplit : p.numArcs = ∑ c ∈ s,
        (Finset.univ.filter fun i => i < S.arc i ∧ closureUnder S.arc T.arc i = c.1).card := by
      rw [numArcs, Finset.card_eq_sum_card_fiberwise (t := s) (f := fun i =>
        (⟨closureUnder S.arc T.arc i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ :
          {c // c ∈ Finset.univ.image (closureUnder S.arc T.arc)}))]
      · refine Finset.sum_congr rfl fun c hc => congrArg Finset.card (Finset.ext fun i => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
        refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
        rw [mem_walls, ← hsurf.mem_closeUp]
        convert (Finset.mem_filter.1 hc).2 using 1
        simp [curveLabel, h.2]
      · intro i hi
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi
        rw [Finset.mem_coe, hs, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hsurf.mem_closeUp (inr (inr i))).2 (mem_walls.1 hi.1)⟩
    rw [add_degree, map_degree, Cobordism.degree_sum, Multiset.map_map]
    show p.degree + (p.numArcs : ℤ) = _
    rw [hsplit, Nat.cast_sum]
    rfl
  · rw [add_dots, map_dots, Cobordism.dots_sum, Multiset.map_map,
      Multiset.sum_eq_zero fun _ h => Multiset.eq_of_mem_replicate
        (by simpa [Multiset.map_const'] using h)]
    rfl

/-- The curves of a cobordism into further circles `C`, as the curves without `C` beside `C`. -/
def heldLabel {C : Type} [Fintype C] [DecidableEq C] :
    Atom (Smoothing.ofCircles (BoundaryCurve S (T.addCircles C))) Smoothing.empty →
      Atom (Smoothing.ofCircles (BoundaryCurve S T)) (Smoothing.empty.addCircles C) :=
  Sum.elim (Sum.elim (fun s => inl (inl s)) (Sum.elim
    (Sum.elim (fun t => inl (inr (inl t))) fun e => inr (inl (inr e)))
    fun c => inl (inr (inr c))))
    fun a => a.elim (fun i => i.elim0) fun i => i.elim0

theorem heldLabel_bijective {C : Type} [Fintype C] [DecidableEq C] :
    Function.Bijective (heldLabel (S := S) (T := T) (C := C)) :=
  Function.bijective_iff_has_inverse.2 ⟨
    Sum.elim (Sum.elim (fun s => inl (inl s))
      (Sum.elim (fun t => inl (inr (inl (inl t)))) fun c => inl (inr (inr c))))
      (Sum.elim (Sum.elim (fun i => i.elim0) fun e => inl (inr (inl (inr e))))
        fun i => i.elim0), by
    rintro ((a | (a | a) | a) | a | a) <;> first | exact a.elim0 | rfl, by
    rintro ((a | a | a) | (a | a) | a) <;> first | exact a.elim0 | rfl⟩

/-- A cobordism into further circles seen from its curves, the further circles kept in the
target. -/
def closeUpHeld {C : Type} [Fintype C] [DecidableEq C] (X : Cobordism S (T.addCircles C)) :
    Cobordism (Smoothing.ofCircles (BoundaryCurve S T)) (Smoothing.empty.addCircles C) where
  components := X.closeUp.components.map (ComponentData.map heldLabel)
  countP_eq_one a := by
    obtain ⟨b, rfl⟩ := heldLabel_bijective.2 a
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    simpa [heldLabel_bijective.1.mem_finset_image] using X.closeUp.countP_eq_one b
  isSurface q hq := by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨g, hg⟩ := p.isSurface_zero_iff.1 (X.closeUp.isSurface p hp)
    refine (ComponentData.isSurface_zero_iff _).2 ⟨g, ?_⟩
    rw [map_degree, map_boundary, Finset.card_image_of_injective _ heldLabel_bijective.1]
    exact hg

/-- Seeing a cobordism from its curves carries local pictures along. -/
theorem closeUp_comp_sideBySide {C : Type} [Fintype C] [DecidableEq C]
    (X : Cobordism S (T.addCircles C)) (P : Cobordism (Smoothing.ofCircles C) Smoothing.empty) :
    (X.comp (sideBySide (Cobordism.id T) P)).closeUp =
      X.closeUpHeld.comp (sideBySide (Cobordism.id Smoothing.empty) P) := by
  let A := Atom (Smoothing.ofCircles (BoundaryCurve S T)) (Smoothing.empty.addCircles C)
  let ι : Atom (Smoothing.ofCircles (BoundaryCurve S (T.addCircles C))) Smoothing.empty → A :=
    heldLabel
  have hι : Function.Bijective ι := heldLabel_bijective
  let Y := X.closeUpHeld
  refine Cobordism.ext ?_
  let ν : Atom S (T.addCircles C) → A := ι ∘ curveLabel
  let E := (arcPieces S T).map (ComponentData.map (keepIncl (C := C)))
  have hE : (arcPieces S (T.addCircles C)).map (ComponentData.map ι) = E := by
    simp only [E, arcPieces, Multiset.map_map]
    refine Multiset.map_congr rfl fun c _ => ComponentData.ext ?_ rfl rfl
    simp only [Function.comp_apply, map_boundary, Finset.image_singleton]
    rfl
  have hP : (P.components.map (ComponentData.map (pictureIncl (S := S) (T := T)))).map
      (ComponentData.map ν) = P.components.map (ComponentData.map
        (pictureIncl (S := Smoothing.ofCircles (BoundaryCurve S T)) (T := Smoothing.empty))) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    rw [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext a
    rcases a with a | a | a
    · rfl
    all_goals exact a.elim0
  have hY : Y.components = amalgamate (X.components.map (ComponentData.map ν) + E) := by
    show X.closeUp.components.map (ComponentData.map ι) = _
    rw [closeUp_components, ← amalgamate_map hι.1, Multiset.map_add, hE, Multiset.map_map]
    refine congrArg amalgamate (congrArg (· + E) (Multiset.map_congr rfl fun p _ => ?_))
    exact ComponentData.map_map _ _ _
  set Z := amalgamate (X.components + P.components.map (ComponentData.map pictureIncl)) with hZ
  rw [closeUp_components, fill_components, fill_components, hY, amalgamate_amalgamate_add, ← hZ,
    add_right_comm, ← hP, ← Multiset.map_add, ← amalgamate_map_amalgamate_add ν
        (X.components + _), ← hZ]
  rw [show arcPieces S T = E.map (comap keepIncl) by
    rw [Multiset.map_map]
    exact ((Multiset.map_congr rfl fun p _ => comap_map _ keepIncl_injective).trans
      (Multiset.map_id' _)).symm]
  rw [Multiset.map_map, show Z.map (ComponentData.map curveLabel ∘ comap keepIncl) =
      (Z.map (ComponentData.map ν)).map (comap keepIncl) by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => map_comap_of_pullback _ ?_ ?_ p
    · rintro (a | a | a) <;> rfl
    · rintro (c | (c | c) | c) (b | b | b) e <;>
        first | exact b.elim0 | (simp [ν, ι, heldLabel, curveLabel, keepIncl] at e)
      · exact ⟨inl c, rfl, congrArg inl e⟩
      · exact ⟨inr (inl c), rfl, congrArg inl e⟩
      · exact ⟨inr (inr c), rfl, congrArg inl e⟩]
  rw [← Multiset.map_add]
  refine amalgamate_map_comap_of_forgotten keepIncl fun a ha => ?_
  rcases a with c | (i | e) | i
  · exact absurd ⟨inl c, rfl⟩ ha
  · exact i.elim0
  · rw [Multiset.countP_add, (Multiset.countP_eq_zero (s := E)).2 fun q hq => ?_, add_zero,
      Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    · refine le_trans (le_of_eq (Multiset.countP_congr rfl fun Q _ => propext ?_))
        (isSeparated_amalgamate _ (inr (inl (inr e))))
      simp only [map_boundary, Finset.mem_image]
      refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
      rintro ⟨(b | (b | b) | b), hb, hbe⟩ <;> simp [ν, ι, heldLabel, curveLabel] at hbe
      exact hbe ▸ hb
    · obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hq
      intro h
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
      rcases b with b | b | b <;> simp [keepIncl] at hb
  · exact i.elim0

end Cobordism

variable {k : Type*} [CommRing k] {R : Set (LocalPicture k)}

/-- Seeing cobordisms from their curves respects local relations. -/
theorem localSubmodule_le_comap_closeUp :
    localSubmodule R S T ≤ (localSubmodule R (Smoothing.ofCircles (BoundaryCurve S T))
      Smoothing.empty).comap (Finsupp.lmapDomain k k Cobordism.closeUp) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨r, hr, X, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, Finsupp.lmapDomain_apply, glueLocal,
    ← Finsupp.mapDomain_comp, show (Cobordism.closeUp ∘ fun P => X.comp
      (sideBySide (Cobordism.id T) P)) = fun P =>
        X.closeUpHeld.comp (sideBySide (Cobordism.id Smoothing.empty) P) from
      funext X.closeUp_comp_sideBySide]
  exact glueLocal_mem hr X.closeUpHeld

open scoped Classical in
/-- A cobordism of genus zero without dots and closed components is killed by zero only. -/
theorem eq_zero_of_smul_localClass {f : Cobordism S T} (hu : f.IsUndotted)
    (hne : ∀ p ∈ f.components, p.boundary.Nonempty)
    (hg : ∀ p ∈ f.components, p.degree + p.numArcs = 2 - (boundaryCircles p : ℤ)) {c : k}
    (h : c • localClass (localRelations k) f = 0) : c = 0 := by
  obtain ⟨x, y, hxy⟩ := exists_cobordismCoeff_eq_one (k := k) f.closeUp
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
      exact hu p hp)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
      exact (hne p hp).image _)
    fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
      refine genus_eq ?_
      rw [ComponentData.IsSurface.card_closeUp]
      exact (hg p hp).trans (by ring)
  have h' := congrArg (fun v => localValue k _ _ (Submodule.mapQ _ _ _
    localSubmodule_le_comap_closeUp v) (Pi.single x 1) y) h
  simp only [map_smul, _root_.map_zero, LinearMap.smul_apply, LinearMap.zero_apply, Pi.smul_apply,
    Pi.zero_apply, localClass, Submodule.mapQ_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, smul_eq_mul] at h'
  rwa [← localClass, localValue_single, hxy, mul_one] at h'

end Canon.BarNatan
