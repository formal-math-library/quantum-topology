import Canon.Lemmas.WFoam.Symbol.AltSum

/-!
# The combination of foams of a foam diagram with all crossings singular

`WFoamB.altClass K M u d` is the combination of the classes of the foam diagrams got from `d` by
keeping some of its crossings, with the sign `(-1)` to the number of crossings removed: the
foam in which every crossing of `d` is semi-virtual. It is the combination of foams that an
arrow diagram stands for, when `d` is that diagram with positive crossings for arrows
(`WFoamB.mapDomain_resolution_eq_altClass`). It turns disjoint union into the product
(`WFoamB.altClass_juxt`) and commutes with the action of wiring diagrams
(`WFoamB.altClass_rewire`).
-/

namespace WFoamB

open Diagram

variable (K : Type*) [Field K] {κ : Type} (M : Diagram Bool → Diagram Bool → Prop)
  (u : κ → Diagram Bool → Diagram Bool)

/-- The class of a foam diagram. -/
def classOf (d : Diagram Bool) : FoamClass M u :=
  Quot.mk _ d

/-- The class of the foam diagram in which only the crossings in `S` are kept, as a
combination. -/
noncomputable def keptClass (d : Diagram Bool) (S : Finset ℕ) : FoamClass M u →₀ K :=
  Finsupp.single (classOf M u (d.kept S)) 1

/-- The alternating sum of the classes of the diagrams with some of the crossings of `d`
kept: every crossing of `d` is replaced by the difference of itself and no crossing. -/
noncomputable def altClass (d : Diagram Bool) : FoamClass M u →₀ K :=
  altSum K (keptClass K M u d) (Finset.range d.chords.length)

variable {K M u}

/-- Related diagrams have the same class. -/
theorem classOf_eq {d d' : Diagram Bool} (h : Cong M u d d') : classOf M u d = classOf M u d' :=
  Quot.sound h

/-- The class of a disjoint union of valid diagrams. -/
theorem classOf_juxt {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid) :
    classOf M u (Diagram.juxt a b) = (classOf M u a).juxt (classOf M u b) :=
  (congrArg (Quot.mk _) (properJuxt_of_valid ha hb)).symm

/-- The class of the image of a valid diagram under a wiring diagram. -/
theorem classOf_rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    {d : Diagram Bool} (hd : d.Valid) :
    classOf M u (Diagram.rewire D d) = (classOf M u d).rewire D :=
  (congrArg (Quot.mk _) (properOp_of_valid hd (hd.rewire D))).symm

/-- The class of the image of a valid diagram under an auxiliary operation that keeps it
valid. -/
theorem classOf_aux (i : κ) {d : Diagram Bool} (hd : d.Valid) (hd' : (u i d).Valid) :
    classOf M u (u i d) = (classOf M u d).aux i :=
  (congrArg (Quot.mk _) (properOp_of_valid hd hd')).symm

/-- A diagram without crossings is its own combination. -/
theorem altClass_of_chords_eq_nil {d : Diagram Bool} (hd : d.Valid) (h : d.chords = []) :
    altClass K M u d = Finsupp.single (classOf M u d) 1 := by
  rw [altClass, h, List.length_nil, Finset.range_zero, altSum_empty, keptClass,
    kept_eq_self hd (by simp [h])]

/-- The combination of the diagram with the crossings in `U` is the alternating sum over
`U`. -/
theorem altClass_kept {d : Diagram Bool} {U : Finset ℕ}
    (hU : U ⊆ Finset.range d.chords.length) :
    altClass K M u (d.kept U) = altSum K (keptClass K M u d) U := by
  rw [altClass, chords_kept, length_keptAttrs,
    rank_eq_card fun k hk => Finset.mem_range.1 (hU hk), ← image_rank_eq_range,
    altSum_image _ (rank_injOn U)]
  refine altSum_congr fun S hS => ?_
  unfold keptClass
  rw [kept_kept, keptOf_image_rank hS]

/-- Two diagrams with the same number of crossings whose subdiagrams are related give the same
combination. -/
theorem altClass_eq_of_cong {d d' : Diagram Bool} (hn : d'.chords.length = d.chords.length)
    (h : ∀ S ⊆ Finset.range d.chords.length, Cong M u (d.kept S) (d'.kept S)) :
    altClass K M u d = altClass K M u d' := by
  unfold altClass
  rw [hn]
  refine altSum_congr fun S hS => ?_
  unfold keptClass
  rw [classOf_eq (h S hS)]

/-- A crossing whose presence does not change the class makes the combination vanish. -/
theorem altClass_eq_zero {d : Diagram Bool} {c : ℕ} (hc : c < d.chords.length)
    (h : ∀ S ⊆ (Finset.range d.chords.length).erase c,
      Cong M u (d.kept (insert c S)) (d.kept S)) :
    altClass K M u d = 0 := by
  refine altSum_eq_zero (Finset.mem_range.2 hc) fun S hS => ?_
  unfold keptClass
  rw [classOf_eq (h S hS)]

/-- The disjoint union of combinations of classes, linear in both. -/
noncomputable def juxtClassLin :
    (FoamClass M u →₀ K) →ₗ[K] (FoamClass M u →₀ K) →ₗ[K] (FoamClass M u →₀ K) :=
  Finsupp.linearCombination K fun x => Finsupp.lmapDomain K K (FoamClass.juxt x)

/-- The disjoint union of two classes, as combinations. -/
@[simp] theorem juxtClassLin_single (x y : FoamClass M u) (r s : K) :
    juxtClassLin (Finsupp.single x r) (Finsupp.single y s) =
      Finsupp.single (x.juxt y) (r * s) := by
  simp [juxtClassLin, Finsupp.linearCombination_single]

/-- The combination of a disjoint union is the disjoint union of the combinations. -/
theorem altClass_juxt {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid) :
    altClass K M u (Diagram.juxt a b) =
      juxtClassLin (altClass K M u a) (altClass K M u b) := by
  rw [altClass, altClass, altClass, chords_juxt, List.length_append,
    ← altSum_pair (R := K) juxtClassLin (keptClass K M u b) (p := a.chords.length) ?_]
  · refine altSum_congr fun S _ => ?_
    simp only [keptClass, juxtClassLin_single, mul_one]
    rw [kept_juxt, classOf_juxt (ha.kept _) (hb.kept _)]
  · intro S c hc
    unfold keptClass
    rw [kept_congr ha fun k hk => ?_]
    simp [show k ≠ c by omega]

/-- The combination of the image under a wiring diagram is the image of the combination. -/
theorem altClass_rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    {d : Diagram Bool} (hd : d.Valid) :
    altClass K M u (Diagram.rewire D d) =
      Finsupp.mapDomain (FoamClass.rewire D) (altClass K M u d) := by
  rw [altClass, altClass, chords_rewire, ← Finsupp.lmapDomain_apply K K, map_altSum]
  refine altSum_congr fun S _ => ?_
  rw [Finsupp.lmapDomain_apply, keptClass, keptClass, Finsupp.mapDomain_single, kept_rewire,
    classOf_rewire D (hd.kept S)]

/-- A foam diagram got from an arrow diagram by a resolution keeps the arrows resolved into
crossings. -/
theorem resolve_eq_kept {d : Diagram Unit} (hd : (d.mapChords fun _ => true).Valid)
    {S : Finset ℕ} (hS : S ⊆ Finset.range d.chords.length) :
    IsHomomorphicExpansion.resolve d S = (d.mapChords fun _ => true).kept S := by
  have hn : (d.mapChords fun _ => true).chords.length = d.chords.length := List.length_map _
  unfold IsHomomorphicExpansion.resolve
  rw [removeChords_eq_kept hd, hn]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_filter, List.mem_range,
    decide_eq_true_eq, not_and, not_not]
  exact ⟨fun h => h.2 h.1, fun h => ⟨Finset.mem_range.1 (hS h), fun _ => h⟩⟩

/-- The combination of foams that an arrow diagram stands for is the combination of the foam
diagram with a positive crossing for every arrow. -/
theorem mapDomain_resolution_eq_altClass {γ : Type} {G : γ → Diagram Bool} {m : ℕ}
    {α : Skeleton M u} (g : IsHomomorphicExpansion.ArrowGen M u G m α)
    (hd : (g.1.mapChords fun _ => true).Valid) :
    Finsupp.mapDomain Subtype.val (IsHomomorphicExpansion.resolution M u G K m α g) =
      altClass K M u (g.1.mapChords fun _ => true) := by
  rw [altClass, show (g.1.mapChords fun _ => true).chords.length = m from
      (List.length_map _).trans g.2.2.1, IsHomomorphicExpansion.resolution,
    ← Finsupp.lmapDomain_apply K K, map_sum, altSum]
  refine Finset.sum_congr (by rfl) fun S hS => ?_
  rw [Finset.card_range, keptClass, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  refine Eq.trans ?_ (Finsupp.smul_single_one _ _).symm
  exact congrArg (fun x => Finsupp.single (classOf M u x) _)
    (resolve_eq_kept hd (by rw [g.2.2.1]; exact Finset.mem_powerset.1 hS))

end WFoamB
