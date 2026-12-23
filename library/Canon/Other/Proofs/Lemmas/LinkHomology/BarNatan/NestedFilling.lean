import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LabelQuotient
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.NestedCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Relabel
import Canon.Other.Proofs.LinkHomology.BarNatan.ArcDiagramCobordism

/-!
# Cobordisms in two levels of arc diagrams

Cobordisms in the holes of a composite diagram glue to the cobordism that they give when they are
first glued into the inner diagrams and the results into the outer one, up to naming the circles.
-/

namespace Canon.BarNatan

open ComponentData

variable {A N V : Type*} [DecidableEq A]

/-- Labels with the same image are glued when each shares a piece with an anchor of equal image
and anchors with equal images are glued. -/
theorem gluedTogether_of_anchor {X : Multiset (ComponentData A)} (ν : A → N) (pt : V → A)
    (hanchor : ∀ a, ∃ v, ∃ p ∈ X, a ∈ p.boundary ∧ pt v ∈ p.boundary ∧ ν a = ν (pt v))
    (hpt : ∀ v w, ν (pt v) = ν (pt w) → GluedTogether X (pt v) (pt w)) (a b : A) (h : ν a = ν b) :
    GluedTogether X a b := by
  obtain ⟨v, p, hp, hap, hvp, hv⟩ := hanchor a
  obtain ⟨w, q, hq, hbq, hwq, hw⟩ := hanchor b
  intro Q hQ
  rw [GluedTogether.of_mem hp hap hvp Q hQ, hpt v w (hv.symm.trans (h.trans hw)) Q hQ,
    GluedTogether.of_mem hq hwq hbq Q hQ]

end Canon.BarNatan

namespace Canon.ArcCode

open BarNatan BarNatan.ComponentData Sum Relation

section steps

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) {S T : ∀ i, Smoothing (k i)}
  (f : ∀ i, Cobordism (S i) (T i))

/-- Each step along an arc of the diagram or of a smoothing in the holes stays on one piece. -/
theorem exists_piece_of_step {σ : Equiv.Perm (Point k l)}
    (hσ : σ ∈ [holePartner S, holePartner T, D.arc]) (x : Point k l) :
    ∃ p ∈ D.gluingPieces f, D.pointLabel S T x ∈ p.boundary ∧
      D.pointLabel S T (σ x) ∈ p.boundary := by
  obtain ⟨p, hp, h₁, h₂⟩ := D.exists_piece_of_point f x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases x with ⟨i, j⟩ | o
  · obtain ⟨q, hq, hb, hmem⟩ := D.exists_piece_of_hole f i (inr (inr j))
    obtain ⟨hcl, -⟩ := (f i).isSurface q hq
    have h := hcl j (by simpa [walls] using hb)
    rcases hσ with rfl | rfl | rfl
    · exact ⟨_, hmem, Finset.mem_image.2 ⟨_, hb, rfl⟩,
        Finset.mem_image.2 ⟨inr (inr ((S i).arc j)), by simpa [walls] using h.1, rfl⟩⟩
    · exact ⟨_, hmem, Finset.mem_image.2 ⟨_, hb, rfl⟩,
        Finset.mem_image.2 ⟨inr (inr ((T i).arc j)), by simpa [walls] using h.2, rfl⟩⟩
    · exact ⟨p, hp, h₁, h₂⟩
  · rcases hσ with rfl | rfl | rfl
    exacts [⟨p, hp, h₁, h₁⟩, ⟨p, hp, h₁, h₁⟩, ⟨p, hp, h₁, h₂⟩]

end steps

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i)) (S T : ∀ i j, Smoothing (k' i j))

theorem nestClasses_mono {Us Vs : List (∀ i j, Smoothing (k' i j))} (h : Us ⊆ Vs)
    {a b : NestPoint k' k l} (hab : D.nestClasses E Us a b) : D.nestClasses E Vs a b :=
  hab.mono fun _ _ h' => h'.imp_right fun ⟨U, hU, e⟩ => ⟨U, h hU, e⟩

theorem compSteps_mono {U : ∀ i j, Smoothing (k' i j)} {Us : List (∀ i j, Smoothing (k' i j))}
    (hU : U ∈ Us) {x y : Point (compHoles k') l}
    (h : EqvGen (Step [holePartner (compFamily U), (D.comp E).arc]) x y) :
    EqvGen (Step (D.compSteps E Us)) x y :=
  h.mono fun _ _ ⟨σ, hσ, e⟩ => ⟨σ, by
    rcases List.mem_cons.1 hσ with rfl | hσ
    · exact D.compSteps_partner_mem E Us hU
    · exact List.mem_singleton.1 hσ ▸ D.compSteps_arc_mem E Us, e⟩

/-- The labels of cobordisms in two levels of diagrams: the circles at both ends and the classes of
marked points. -/
abbrev NestLabel : Type :=
  (((Σ i, Σ j, (S i j).Circle) ⊕ Σ i, Σ j, (T i j).Circle) ⊕ D.NestFree E) ⊕
    Quotient (D.nestClasses E [S, T])

noncomputable local instance : DecidableEq (D.NestLabel E S T) :=
  Classical.decEq _

noncomputable local instance : Fintype (D.NestLabel E S T) :=
  Fintype.ofFinite _

/-- The label of a marked point. -/
def nestClass (z : NestPoint k' k l) : D.NestLabel E S T :=
  inr (Quotient.mk _ z)

theorem nestClass_eq_iff {z z' : NestPoint k' k l} :
    D.nestClass E S T z = D.nestClass E S T z' ↔ D.nestClasses E [S, T] z z' :=
  ⟨fun h => Quotient.exact (inr_injective h), fun h => congrArg inr (Quotient.sound h)⟩

/-- The label of a circle of the source. -/
def nestLeft : D.NestCircle E S → D.NestLabel E S T :=
  Sum.elim (Sum.elim (inl ∘ inl ∘ inl) (inl ∘ inr)) fun c =>
    inr (Quotient.map' id (fun _ _ h => D.nestClasses_mono E (by simp) h) c.1)

/-- The label of a circle of the target. -/
def nestRight : D.NestCircle E T → D.NestLabel E S T :=
  Sum.elim (Sum.elim (inl ∘ inl ∘ inr) (inl ∘ inr)) fun c =>
    inr (Quotient.map' id (fun _ _ h => D.nestClasses_mono E (by simp) h) c.1)

/-- The labels of a cobordism in an innermost hole. -/
def nestHoleLabel (i : Fin d) (j : Fin (d' i)) : Atom (S i j) (T i j) → D.NestLabel E S T :=
  Sum.elim (fun c => inl (inl (inl ⟨i, j, c⟩)))
    (Sum.elim (fun c => inl (inl (inr ⟨i, j, c⟩))) fun x => D.nestClass E S T (inl ⟨i, inl ⟨j, x⟩⟩))

/-- The cobordisms in the innermost holes, on the common labels. -/
noncomputable def nestPieces (g : ∀ i j, Cobordism (S i j) (T i j)) :
    Multiset (ComponentData (D.NestLabel E S T)) :=
  (Finset.univ : Finset (Fin d)).val.bind fun i =>
    (Finset.univ : Finset (Fin (d' i))).val.bind fun j =>
      (g i j).components.map (ComponentData.map (D.nestHoleLabel E S T i j))

/-- The labels of the filled composite, on the common labels. -/
noncomputable def compLabel :
    (D.comp E).FillLabel (compFamily S) (compFamily T) → D.NestLabel E S T :=
  Sum.elim
    (Sum.elim (fun c => D.nestLeft E S T (D.compCircleEquiv E S c))
      (Sum.elim (fun c => D.nestRight E S T (D.compCircleEquiv E T c))
        fun o => D.nestClass E S T (inr (inr o))))
    fun x => D.nestClass E S T (compPoint k' k l (inl x))

/-- The labels of the outer diagram filled with inner fillings, on the common labels. -/
noncomputable def innerLabel :
    Atom (D.fillSmoothing (innerFill E S)) (D.fillSmoothing (innerFill E T)) →
      D.NestLabel E S T :=
  Sum.elim (fun c => D.nestLeft E S T (D.innerCircleEquiv E S c))
    (Sum.elim (fun c => D.nestRight E S T (D.innerCircleEquiv E T c))
      fun o => D.nestClass E S T (inr (inr o)))

theorem compLabel_pointLabel (x : Point (compHoles k') l) :
    D.compLabel E S T ((D.comp E).pointLabel (compFamily S) (compFamily T) x) =
      D.nestClass E S T (compPoint k' k l x) := by
  rcases x with x | o <;> rfl

theorem compLabel_free_left (c : Fin (D.comp E).numFreeCircles) :
    D.compLabel E S T (inl (inl (inr (inr c)))) =
      Sum.elim (fun a => inl (inr a)) (fun C => D.nestClass E S T C.point)
        (D.compFreeEquiv E c) := by
  simp only [compLabel, compCircleEquiv, Sum.elim_inl, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inr]
  rcases D.compFreeEquiv E c with a | C <;> rfl

theorem compLabel_free_right (c : Fin (D.comp E).numFreeCircles) :
    D.compLabel E S T (inl (inr (inl (inr (inr c))))) =
      D.compLabel E S T (inl (inl (inr (inr c)))) := by
  rw [compLabel_free_left]
  simp only [compLabel, compCircleEquiv, Sum.elim_inl, Sum.elim_inr, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inr]
  rcases D.compFreeEquiv E c with a | C <;> rfl

/-- The anchors among the labels of the filled composite: marked points, and one label for each
circle in the holes and each closed arc. -/
def compAnchor :
    Point (compHoles k') l ⊕ (((Σ p, (compFamily S p).Circle) ⊕ Σ p, (compFamily T p).Circle) ⊕
      Fin (D.comp E).numFreeCircles) → (D.comp E).FillLabel (compFamily S) (compFamily T) :=
  Sum.elim ((D.comp E).pointLabel _ _) (Sum.elim
    (Sum.elim (fun c => inl (inl (inl c))) fun c => inl (inr (inl (inl c))))
    fun c => inl (inl (inr (inr c))))

theorem compLabel_surjective : Function.Surjective (D.compLabel E S T) := by
  rintro ((( c | c) | a) | z)
  · obtain ⟨c, rfl⟩ := (compHoleEquiv S).surjective c
    exact ⟨inl (inl (inl c)), rfl⟩
  · obtain ⟨c, rfl⟩ := (compHoleEquiv T).surjective c
    exact ⟨inl (inr (inl (inl c))), rfl⟩
  · refine ⟨inl (inl (inr (inr ((D.compFreeEquiv E).symm (inl a))))), ?_⟩
    rw [compLabel_free_left, Equiv.apply_symm_apply]
    rfl
  · obtain ⟨z, rfl⟩ := Quotient.exists_rep z
    rcases D.exists_arcPaths E z with ⟨a, ha⟩ | ⟨C, hC⟩
    · exact ⟨_, (D.compLabel_pointLabel E S T a).trans
        ((D.nestClass_eq_iff E S T).2 (.symm _ _ (D.nestClasses_of_arcPaths E _ ha)))⟩
    · refine ⟨inl (inl (inr (inr ((D.compFreeEquiv E).symm (inr C))))), ?_⟩
      rw [compLabel_free_left, Equiv.apply_symm_apply]
      exact (D.nestClass_eq_iff E S T).2 (D.nestClasses_of_arcPaths E _ hC)

theorem compLabel_joiningPieces :
    ∀ z ∈ (D.comp E).joiningPieces (compFamily S) (compFamily T), ∀ a ∈ z.boundary,
      ∀ b ∈ z.boundary, D.compLabel E S T a = D.compLabel E S T b := by
  intro z hz
  suffices ∃ n, ∀ a ∈ z.boundary, D.compLabel E S T a = n from
    fun a ha b hb => this.elim fun n hn => (hn a ha).trans (hn b hb).symm
  rcases (D.comp E).mem_joiningPieces.1 hz with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
  · refine ⟨D.nestClass E S T (compPoint k' k l x), fun a ha => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    rw [compLabel_pointLabel]
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rfl
    · obtain rfl := Finset.mem_singleton.1 hy
      exact (D.nestClass_eq_iff E S T).2 (.symm _ _ (D.nestClasses_compPoint E _
        (.rel _ _ ⟨_, D.compSteps_arc_mem E _, rfl⟩)))
  · refine ⟨D.compLabel E S T (inl (inl (inr (inr c)))), fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rfl
    · rw [Finset.mem_singleton.1 ha]
      exact D.compLabel_free_right E S T c
  all_goals
    refine ⟨D.nestClass E S T (compPoint k' k l (loopPoint C)), fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rfl
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
      rw [compLabel_pointLabel]
      exact (D.nestClass_eq_iff E S T).2 (.symm _ _ (D.nestClasses_compPoint E _
        (D.compSteps_mono E (by simp) (eqvGen_loopPoint hy))))

variable {S T} (g : ∀ i j, Cobordism (S i j) (T i j))

/-- The cobordisms at the holes of the composite. -/
abbrev compCobordisms (p : Fin (∑ i, d' i)) :
    Cobordism (compFamily S p) (compFamily T p) :=
  g (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

theorem compLabel_glued (a b : (D.comp E).FillLabel (compFamily S) (compFamily T))
    (h : D.compLabel E S T a = D.compLabel E S T b) :
    GluedTogether ((D.comp E).gluingPieces (compCobordisms g)) a b := by
  refine gluedTogether_of_anchor _ (D.compAnchor E S T) (fun a => ?_) (fun v w h => ?_) a b h
  · rcases a with ((c | C | c) | (c | C | c) | o) | x
    · obtain ⟨q, -, hb, hq⟩ := (D.comp E).exists_piece_of_hole (compCobordisms g) c.1 (inl c.2)
      exact ⟨inr (inl (inl c)), _, hq, Finset.mem_image.2 ⟨_, hb, rfl⟩,
        Finset.mem_image.2 ⟨_, hb, rfl⟩, rfl⟩
    · exact ⟨inl (loopPoint C), _, Multiset.mem_add.2 (.inr
          ((D.comp E).mem_joiningPieces.2 (.inr (.inr (.inl ⟨C, rfl⟩))))),
        Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (loopPoint_mem C)),
        (D.compLabel_pointLabel E S T _).symm⟩
    · exact ⟨inr (inr c), _, Multiset.mem_add.2 (.inr
          ((D.comp E).mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩)))),
        Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, rfl⟩
    · obtain ⟨q, -, hb, hq⟩ :=
        (D.comp E).exists_piece_of_hole (compCobordisms g) c.1 (inr (inl c.2))
      exact ⟨inr (inl (inr c)), _, hq, Finset.mem_image.2 ⟨_, hb, rfl⟩,
        Finset.mem_image.2 ⟨_, hb, rfl⟩, rfl⟩
    · exact ⟨inl (loopPoint C), _, Multiset.mem_add.2 (.inr
          ((D.comp E).mem_joiningPieces.2 (.inr (.inr (.inr ⟨C, rfl⟩))))),
        Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (loopPoint_mem C)),
        (D.compLabel_pointLabel E S T _).symm⟩
    · exact ⟨inr (inr c), _, Multiset.mem_add.2 (.inr
          ((D.comp E).mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩)))),
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _,
        D.compLabel_free_right E S T c⟩
    · obtain ⟨p, hp, h, -⟩ := (D.comp E).exists_piece_of_point (compCobordisms g) (inr o)
      exact ⟨inl (inr o), p, hp, h, h, rfl⟩
    · obtain ⟨p, hp, h, -⟩ := (D.comp E).exists_piece_of_point (compCobordisms g) (inl x)
      exact ⟨inl (inl x), p, hp, h, h, rfl⟩
  · let u := ((compHoleEquiv S).sumCongr (compHoleEquiv T)).sumCongr (D.compFreeEquiv E)
    let val : ((Σ i, Σ j, (S i j).Circle) ⊕ Σ i, Σ j, (T i j).Circle) ⊕
        (D.NestFree E ⊕ D.ArcLoop E) → D.NestLabel E S T :=
      Sum.elim (inl ∘ inl) (Sum.elim (inl ∘ inr) fun C => D.nestClass E S T C.point)
    have hR : ∀ r, D.compLabel E S T (D.compAnchor E S T (inr r)) = val (u r) := by
      rintro ((c | c) | c)
      exacts [rfl, rfl, D.compLabel_free_left E S T c]
    have hpp : ∀ x r, D.compLabel E S T (D.compAnchor E S T (inl x)) ≠
        D.compLabel E S T (D.compAnchor E S T (inr r)) := fun x r h => by
      rw [hR, compAnchor, Sum.elim_inl, compLabel_pointLabel] at h
      generalize u r = m at h
      rcases m with a | a | C
      · exact inr_ne_inl h
      · exact inr_ne_inl h
      · exact C.not_arcPaths_compPoint x
          (C.arcPaths_of_nestClasses (.symm _ _ ((D.nestClass_eq_iff E S T).1 h)))
    have hval : Function.Injective val := by
      rintro (a | a | C) (b | b | C') h
      all_goals first
        | exact absurd h inl_ne_inr
        | exact absurd h inr_ne_inl
        | exact absurd (inl_injective h) inl_ne_inr
        | exact absurd (inl_injective h) inr_ne_inl
        | exact congrArg inl (inl_injective (inl_injective h))
        | exact congrArg (inr ∘ inl) (inr_injective (inl_injective h))
        | exact congrArg (inr ∘ inr) (ArcLoop.eq_of_arcPaths
            (C.arcPaths_of_nestClasses ((D.nestClass_eq_iff E S T).1 h)))
    rcases v with x | r <;> rcases w with y | r'
    · simp only [compAnchor, Sum.elim_inl, compLabel_pointLabel, nestClass_eq_iff,
        nestClasses_compPoint_iff] at h
      exact GluedTogether.of_eqvGen ((D.comp E).pointLabel _ _) (fun σ hσ z => by
        obtain ⟨p, hp, h₁, h₂⟩ :=
          (D.comp E).exists_piece_of_step (compCobordisms g) (σ := σ) hσ z
        exact .of_mem hp h₁ h₂) h
    · exact absurd h (hpp x r')
    · exact absurd h.symm (hpp y r)
    · rw [hR, hR] at h
      cases u.injective (hval h)
      exact fun _ _ => Iff.rfl

/-- The filled composite, read on the common labels. -/
theorem comp_fillComponents_eq :
    (D.comp E).fillComponents (compFamily S) (compFamily T)
        (fun p => (compCobordisms g p).components) =
      (amalgamate (pointPieces (D.NestLabel E S T) + D.nestPieces E S T g)).map
        (comap (D.compLabel E S T ∘ inl)) := by
  rw [(D.comp E).fillComponents_eq_map_comap (compCobordisms g) (D.compLabel E S T)
    (D.compLabel_surjective E S T) (D.compLabel_joiningPieces E S T) (D.compLabel_glued E g)]
  congr 3
  rw [holePieces, Multiset.map_bind, nestPieces,
    ← Multiset.map_univ_val_equiv (finSigmaFinEquiv : (Σ i, Fin (d' i)) ≃ _),
    Multiset.bind_map, show (Finset.univ : Finset (Σ i, Fin (d' i))).val =
      (Finset.univ : Finset (Fin d)).val.bind fun i =>
        (Finset.univ : Finset (Fin (d' i))).val.map (Sigma.mk i) from rfl, Multiset.bind_assoc]
  refine Multiset.bind_congr fun i _ => ?_
  rw [Multiset.bind_map]
  refine Multiset.bind_congr fun j _ => ?_
  have key : ∀ p (q : Σ i, Fin (d' i)), finSigmaFinEquiv.symm p = q →
      Multiset.map (ComponentData.map (D.compLabel E S T))
          ((compCobordisms g p).components.map
            (ComponentData.map ((D.comp E).holeLabel (compFamily S) (compFamily T) p))) =
        (g q.1 q.2).components.map (ComponentData.map (D.nestHoleLabel E S T q.1 q.2)) := by
    rintro p _ rfl
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ => ?_
    rw [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext a
    rcases a with c | c | x <;> rfl
  exact key _ ⟨i, j⟩ (Equiv.symm_apply_apply _ _)

variable (S T)

/-- The labels of the outer diagram with inner fillings, and the segments over inner marked points
in the innermost holes. -/
abbrev FlatLabel : Type :=
  D.FillLabel (innerFill E S) (innerFill E T) ⊕ Σ i, Σ j, Fin (k' i j)

/-- The labels of an inner filling among those of both levels. -/
def flatIncl (i : Fin d) : (E i).FillLabel (S i) (T i) → D.FlatLabel E S T :=
  Sum.map (D.holeLabel (innerFill E S) (innerFill E T) i) fun x => ⟨i, x⟩

/-- The vertical segment over a point of either level. -/
def flatPoint : NestPoint k' k l → D.FlatLabel E S T :=
  Sum.elim (fun z => D.flatIncl E S T z.1 ((E z.1).pointLabel _ _ z.2))
    fun x => inl (D.pointLabel _ _ x)

/-- The labels of both levels, on the common labels. -/
noncomputable def flatLabel : D.FlatLabel E S T → D.NestLabel E S T :=
  Sum.elim (Sum.elim (D.innerLabel E S T) fun x => D.nestClass E S T (inr (inl x)))
    fun x => D.nestClass E S T (inl ⟨x.1, inl x.2⟩)

/-- The anchors of both levels: the points, and one label for each circle in the holes and each
closed arc. -/
def flatAnchor :
    NestPoint k' k l ⊕ (((Σ i, Σ j, (S i j).Circle) ⊕ Σ i, Σ j, (T i j).Circle) ⊕ D.NestFree E) →
      D.FlatLabel E S T :=
  Sum.elim (D.flatPoint E S T) (Sum.elim
    (Sum.elim (fun c => D.flatIncl E S T c.1 (inl (inl (inl c.2))))
      fun c => D.flatIncl E S T c.1 (inl (inr (inl (inl c.2)))))
    (Sum.elim (fun c => inl (inl (inl (inr (inr c)))))
      fun c => D.flatIncl E S T c.1 (inl (inl (inr (inr c.2))))))

theorem flatLabel_point (z : NestPoint k' k l) :
    D.flatLabel E S T (D.flatPoint E S T z) = D.nestClass E S T z := by
  rcases z with ⟨i, x | o⟩ | x | o
  · rfl
  · exact (D.nestClass_eq_iff E S T).2 (.rel _ _ (.inl (.inr rfl)))
  · rfl
  · rfl

theorem flatLabel_anchor_inr
    (r : ((Σ i, Σ j, (S i j).Circle) ⊕ Σ i, Σ j, (T i j).Circle) ⊕ D.NestFree E) :
    D.flatLabel E S T (D.flatAnchor E S T (inr r)) = inl r := by
  rcases r with (c | c) | (c | c) <;> rfl

theorem flatPoint_glueSwap (z : NestPoint k' k l) :
    D.flatPoint E S T (glueSwap z) = D.flatPoint E S T z := by
  rcases z with ⟨i, x | o⟩ | x | o <;> rfl

/-- The pieces that either diagram adds, on the labels of both levels. -/
def flatJoining : Multiset (ComponentData (D.FlatLabel E S T)) :=
  ((Finset.univ : Finset (Fin d)).val.bind fun i =>
      ((E i).joiningPieces (S i) (T i)).map (ComponentData.map (D.flatIncl E S T i))) +
    (D.joiningPieces (innerFill E S) (innerFill E T)).map (ComponentData.map inl)

variable {S T}

/-- The cobordisms in the innermost holes, on the labels of both levels. -/
def flatHoles : Multiset (ComponentData (D.FlatLabel E S T)) :=
  (Finset.univ : Finset (Fin d)).val.bind fun i =>
    ((E i).holePieces (S i) (T i) fun j => (g i j).components).map
      (ComponentData.map (D.flatIncl E S T i))

theorem map_flatIncl_mem {i : Fin d} {p : ComponentData ((E i).FillLabel (S i) (T i))}
    (hp : p ∈ (E i).gluingPieces (g i)) :
    p.map (D.flatIncl E S T i) ∈ D.flatJoining E S T + D.flatHoles E g := by
  rcases Multiset.mem_add.1 hp with h | h
  · exact Multiset.mem_add.2 (.inr (Multiset.mem_bind.2
      ⟨i, Finset.mem_univ i, Multiset.mem_map_of_mem _ h⟩))
  · exact Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inl (Multiset.mem_bind.2
      ⟨i, Finset.mem_univ i, Multiset.mem_map_of_mem _ h⟩))))

theorem map_inl_mem {p : ComponentData (D.FillLabel (innerFill E S) (innerFill E T))}
    (hp : p ∈ D.joiningPieces (innerFill E S) (innerFill E T)) :
    (p.map inl : ComponentData (D.FlatLabel E S T)) ∈ D.flatJoining E S T + D.flatHoles E g :=
  Multiset.mem_add.2 (.inl (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp))))

/-- Each label of both levels shares a piece with an anchor of the same common label. -/
theorem exists_flatAnchor (a : D.FlatLabel E S T) :
    ∃ v, ∃ p ∈ D.flatJoining E S T + D.flatHoles E g, a ∈ p.boundary ∧
      D.flatAnchor E S T v ∈ p.boundary ∧
      D.flatLabel E S T a = D.flatLabel E S T (D.flatAnchor E S T v) := by
  rcases a with ((((⟨i, ⟨j, c⟩ | C | c⟩) | C | c) | ((⟨i, ⟨j, c⟩ | C | c⟩) | C | c) | o) | x) |
    ⟨i, x⟩
  · obtain ⟨q, -, hb, hq⟩ := (E i).exists_piece_of_hole (g i) j (inl c)
    exact ⟨inr (inl (inl ⟨i, j, c⟩)), _, D.map_flatIncl_mem E g hq,
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb),
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb), rfl⟩
  · exact ⟨inl (inl ⟨i, loopPoint C⟩), _, D.map_flatIncl_mem E g (Multiset.mem_add.2 (.inr
        ((E i).mem_joiningPieces.2 (.inr (.inr (.inl ⟨C, rfl⟩)))))),
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
      Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (loopPoint_mem C))),
      (D.flatLabel_point E S T (inl ⟨i, loopPoint C⟩)).symm⟩
  · exact ⟨inr (inr (inr ⟨i, c⟩)), _, D.map_flatIncl_mem E g (Multiset.mem_add.2 (.inr
        ((E i).mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩))))),
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), rfl⟩
  · exact ⟨inl (inr (loopPoint C)), _,
      D.map_inl_mem E g (D.mem_joiningPieces.2 (.inr (.inr (.inl ⟨C, rfl⟩)))),
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
      Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (loopPoint_mem C))),
      (D.flatLabel_point E S T (inr (loopPoint C))).symm⟩
  · exact ⟨inr (inr (inl c)), _, D.map_inl_mem E g (D.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩))),
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), rfl⟩
  · obtain ⟨q, -, hb, hq⟩ := (E i).exists_piece_of_hole (g i) j (inr (inl c))
    exact ⟨inr (inl (inr ⟨i, j, c⟩)), _, D.map_flatIncl_mem E g hq,
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb),
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hb), rfl⟩
  · exact ⟨inl (inl ⟨i, loopPoint C⟩), _, D.map_flatIncl_mem E g (Multiset.mem_add.2 (.inr
        ((E i).mem_joiningPieces.2 (.inr (.inr (.inr ⟨C, rfl⟩)))))),
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
      Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (loopPoint_mem C))),
      (D.flatLabel_point E S T (inl ⟨i, loopPoint C⟩)).symm⟩
  · exact ⟨inr (inr (inr ⟨i, c⟩)), _, D.map_flatIncl_mem E g (Multiset.mem_add.2 (.inr
        ((E i).mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩))))),
      Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), rfl⟩
  · exact ⟨inl (inr (loopPoint C)), _,
      D.map_inl_mem E g (D.mem_joiningPieces.2 (.inr (.inr (.inr ⟨C, rfl⟩)))),
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
      Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (loopPoint_mem C))),
      (D.flatLabel_point E S T (inr (loopPoint C))).symm⟩
  · exact ⟨inr (inr (inl c)), _, D.map_inl_mem E g (D.mem_joiningPieces.2 (.inr (.inl ⟨c, rfl⟩))),
      Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), rfl⟩
  · exact ⟨inl (inr (inr o)), _, D.map_inl_mem E g (D.mem_joiningPieces.2 (.inl ⟨inr o, rfl⟩)),
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)),
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)), rfl⟩
  · exact ⟨inl (inr (inl x)), _, D.map_inl_mem E g (D.mem_joiningPieces.2 (.inl ⟨inl x, rfl⟩)),
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)),
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)), rfl⟩
  · obtain ⟨p, hp, h, -⟩ := (E i).exists_piece_of_point (g i) (inl x)
    exact ⟨inl (inl ⟨i, inl x⟩), _, D.map_flatIncl_mem E g hp, Finset.mem_image_of_mem _ h,
      Finset.mem_image_of_mem _ h, rfl⟩

theorem flatPoint_glued {z z' : NestPoint k' k l} (h : D.nestClasses E [S, T] z z') :
    GluedTogether (D.flatJoining E S T + D.flatHoles E g) (D.flatPoint E S T z)
      (D.flatPoint E S T z') := by
  induction h with
  | rel z z' h =>
    rcases h with (rfl | rfl) | ⟨U, hU, rfl⟩
    · rcases z with ⟨i, w⟩ | x
      · obtain ⟨p, hp, h₁, h₂⟩ := (E i).exists_piece_of_point (g i) w
        exact .of_mem (D.map_flatIncl_mem E g hp) (Finset.mem_image_of_mem _ h₁)
          (Finset.mem_image_of_mem _ h₂)
      · exact .of_mem (D.map_inl_mem E g (D.mem_joiningPieces.2 (.inl ⟨x, rfl⟩)))
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)))
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · rw [flatPoint_glueSwap]
      exact fun _ _ => Iff.rfl
    · rcases z with ⟨i, w⟩ | x
      · obtain ⟨p, hp, h₁, h₂⟩ := (E i).exists_piece_of_step (g i)
          (σ := holePartner (U i)) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
            rcases hU with rfl | rfl <;> simp) w
        exact .of_mem (D.map_flatIncl_mem E g hp) (Finset.mem_image_of_mem _ h₁)
          (Finset.mem_image_of_mem _ h₂)
      · exact fun _ _ => Iff.rfl
  | refl => exact fun _ _ => Iff.rfl
  | symm _ _ _ ih => exact fun Q hQ => (ih Q hQ).symm
  | trans _ _ _ _ _ ih ih' => exact fun Q hQ => (ih Q hQ).trans (ih' Q hQ)

theorem flatLabel_glued (a b : D.FlatLabel E S T)
    (h : D.flatLabel E S T a = D.flatLabel E S T b) :
    GluedTogether (D.flatJoining E S T + D.flatHoles E g) a b := by
  refine gluedTogether_of_anchor _ _ (D.exists_flatAnchor E g) (fun v w h => ?_) a b h
  rcases v with z | r <;> rcases w with z' | r' <;>
    simp only [show ∀ z, D.flatAnchor E S T (inl z) = D.flatPoint E S T z from fun _ => rfl,
      flatLabel_point, flatLabel_anchor_inr] at h
  · exact D.flatPoint_glued E g ((D.nestClass_eq_iff E S T).1 h)
  · exact absurd h inr_ne_inl
  · exact absurd h inl_ne_inr
  · cases inl_injective h
    exact fun _ _ => Iff.rfl

theorem flatLabel_joining :
    ∀ z ∈ D.flatJoining E S T, z.degree = 0 ∧ z.dots = 0 ∧ z.boundary.Nonempty ∧
      ∀ a ∈ z.boundary, ∀ b ∈ z.boundary, D.flatLabel E S T a = D.flatLabel E S T b := by
  intro z hz
  suffices z.degree = 0 ∧ z.dots = 0 ∧ z.boundary.Nonempty ∧
      ∃ n, ∀ a ∈ z.boundary, D.flatLabel E S T a = n from
    ⟨this.1, this.2.1, this.2.2.1, fun a ha b hb =>
      this.2.2.2.elim fun n hn => (hn a ha).trans (hn b hb).symm⟩
  simp only [flatJoining, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map] at hz
  rcases hz with ⟨i, -, q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · rcases (E i).mem_joiningPieces.1 hq with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
    · refine ⟨rfl, rfl, ((Finset.insert_nonempty _ _).image _).image _,
        D.nestClass E S T (inl ⟨i, x⟩), fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      refine (D.flatLabel_point E S T (inl ⟨i, y⟩)).trans ((D.nestClass_eq_iff E S T).2 ?_)
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact .refl _
      · obtain rfl := Finset.mem_singleton.1 hy
        exact .symm _ _ (.rel _ _ (.inl (.inl rfl)))
    · refine ⟨rfl, rfl, (Finset.insert_nonempty _ _).image _,
        inl (inr (inr ⟨i, c⟩)), fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rfl
      · rw [Finset.mem_singleton.1 hb]
        rfl
    all_goals
      refine ⟨rfl, rfl, (Finset.insert_nonempty _ _).image _,
        D.nestClass E S T (inl ⟨i, loopPoint C⟩), fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rfl
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
        exact (D.flatLabel_point E S T (inl ⟨i, y⟩)).trans ((D.nestClass_eq_iff E S T).2
          (.symm _ _ (D.nestClasses_mono E (by simp)
            (D.nestClasses_inl E _ (eqvGen_loopPoint hy)))))
  · rcases D.mem_joiningPieces.1 hq with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
    · refine ⟨rfl, rfl, ((Finset.insert_nonempty _ _).image _).image _,
        D.nestClass E S T (inr x), fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      refine (D.flatLabel_point E S T (inr y)).trans ((D.nestClass_eq_iff E S T).2 ?_)
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact .refl _
      · obtain rfl := Finset.mem_singleton.1 hy
        exact .symm _ _ (.rel _ _ (.inl (.inl rfl)))
    · refine ⟨rfl, rfl, (Finset.insert_nonempty _ _).image _,
        inl (inr (inl c)), fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rfl
      · rw [Finset.mem_singleton.1 hb]
        rfl
    all_goals
      refine ⟨rfl, rfl, (Finset.insert_nonempty _ _).image _,
        D.nestClass E S T (inr (loopPoint C)), fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rfl
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
        exact (D.flatLabel_point E S T (inr y)).trans ((D.nestClass_eq_iff E S T).2
          (.symm _ _ (D.nestClasses_mono E (by simp)
            (D.nestClasses_inr E _ (eqvGen_loopPoint hy)))))

theorem flatHoles_map :
    (D.flatHoles E g).map (ComponentData.map (D.flatLabel E S T)) = D.nestPieces E S T g := by
  rw [flatHoles, nestPieces, Multiset.map_bind]
  refine Multiset.bind_congr fun i _ => ?_
  rw [holePieces, Multiset.map_map, Multiset.map_bind]
  refine Multiset.bind_congr fun j _ => ?_
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun r _ => ?_
  rw [Function.comp_apply, Function.comp_apply, ComponentData.map_map, ComponentData.map_map]
  congr 1
  funext a
  rcases a with c | c | x <;> rfl

/-- The outer diagram filled with inner fillings, read on the common labels. -/
theorem inner_fillComponents_eq :
    D.fillComponents (innerFill E S) (innerFill E T)
        (fun i => ((E i).fillCobordism (g i)).components) =
      (amalgamate (pointPieces (D.NestLabel E S T) + D.nestPieces E S T g)).map
        (comap (D.innerLabel E S T)) := by
  let Z := ((Finset.univ : Finset (Fin d)).val.bind fun i =>
      (amalgamate ((E i).gluingPieces (g i))).map (ComponentData.map (D.flatIncl E S T i))) +
    (D.joiningPieces (innerFill E S) (innerFill E T)).map
      (ComponentData.map (inl : _ → D.FlatLabel E S T))
  have hZ : D.holePieces (innerFill E S) (innerFill E T)
        (fun i => ((E i).fillCobordism (g i)).components) +
      D.joiningPieces (innerFill E S) (innerFill E T) = Z.map (comap inl) := by
    rw [Multiset.map_add, Multiset.map_bind, Multiset.map_map, holePieces]
    congr 1
    · refine Multiset.bind_congr fun i _ => ?_
      rw [fillCobordism, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun Q _ => ComponentData.ext (Finset.ext fun a => ?_) rfl rfl
      simp only [Function.comp_apply, map_boundary, mem_comap_boundary, Finset.mem_image]
      exact ⟨fun ⟨b, hb, e⟩ => ⟨inl b, hb, congrArg inl e⟩, fun ⟨b, hb, e⟩ => by
        rcases b with b | x
        · exact ⟨b, hb, inl_injective e⟩
        · cases e⟩
    · conv_lhs => rw [← Multiset.map_id' (D.joiningPieces (innerFill E S) (innerFill E T))]
      refine Multiset.map_congr rfl fun Q _ => ComponentData.ext (Finset.ext fun a => ?_) rfl rfl
      simp
  have hone : ∀ a : D.FlatLabel E S T, a ∉ Set.range inl →
      Z.countP (fun p => a ∈ p.boundary) ≤ 1 := by
    rintro (a | ⟨i, x⟩) ha
    · exact absurd ⟨a, rfl⟩ ha
    have hz : ((D.joiningPieces (innerFill E S) (innerFill E T)).map
        (ComponentData.map (inl : _ → D.FlatLabel E S T))).countP
          (fun p => inr ⟨i, x⟩ ∈ p.boundary) = 0 := Multiset.countP_eq_zero.2 fun p hp h => by
      obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hp
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 h
      cases e
    rw [Multiset.countP_add, hz, add_zero, countP_bind, Finset.sum_map_val,
      Finset.sum_eq_single i]
    · rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      refine le_trans (le_of_eq (Multiset.countP_congr rfl fun Q _ => propext ⟨fun h => ?_,
        fun h => Finset.mem_image.2 ⟨_, h, rfl⟩⟩)) (isSeparated_amalgamate _ (inr x))
      obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
      rcases b with b | y <;> cases e
      exact hb
    · intro i' _ hne
      rw [Multiset.countP_eq_zero]
      intro Q hQ h
      obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hQ
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 h
      rcases b with b | y <;> cases e
      exact hne rfl
    · simp
  have hflat : amalgamate Z = amalgamate (D.flatJoining E S T + D.flatHoles E g) := by
    rw [amalgamate_bind_amalgamate]
    congr 1
    simp only [Multiset.map_add, Multiset.bind_add, flatJoining, flatHoles]
    abel
  rw [fillComponents, hZ, amalgamate_map_comap_of_forgotten _ hone, hflat,
    amalgamate_eq_map_comap (D.flatLabel E S T) (D.flatLabel_joining E)
      (fun a => (D.exists_flatAnchor E g a).elim fun _ ⟨p, hp, ha, _⟩ => ⟨p, hp, ha⟩)
      (by
        rintro (r | c)
        · exact ⟨_, D.flatLabel_anchor_inr E S T r⟩
        · obtain ⟨z, rfl⟩ := Quotient.exists_rep c
          exact ⟨_, D.flatLabel_point E S T z⟩)
      (D.flatLabel_glued E g),
    flatHoles_map, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  rw [Function.comp_apply, Function.comp_apply, comap_comap, comap_comap]
  rfl

/-- A filled composite is the outer diagram filled with inner fillings, up to naming the
circles. -/
theorem nest_fillComponents :
    D.fillComponents (innerFill E S) (innerFill E T)
        (fun i => ((E i).fillCobordism (g i)).components) =
      ((D.comp E).fillComponents (compFamily S) (compFamily T)
        (fun p => (compCobordisms g p).components)).map
          (ComponentData.map (atomMap (D.nestEquiv E S) (D.nestEquiv E T) id)) := by
  set e : Atom ((D.comp E).fillSmoothing (compFamily S))
      ((D.comp E).fillSmoothing (compFamily T)) →
      Atom (D.fillSmoothing (innerFill E S)) (D.fillSmoothing (innerFill E T)) :=
    atomMap (D.nestEquiv E S) (D.nestEquiv E T) id with he
  have hν : ∀ a, D.innerLabel E S T (e a) = D.compLabel E S T (inl a) := by
    rintro (c | c | o)
    · exact congrArg (D.nestLeft E S T) ((D.innerCircleEquiv E S).apply_symm_apply _)
    · exact congrArg (D.nestRight E S T) ((D.innerCircleEquiv E T).apply_symm_apply _)
    · rfl
  have hsurj : ∀ b, ∃ a, e a = b := by
    rintro (c | c | o)
    · exact ⟨inl ((D.nestEquiv E S).symm c), congrArg inl (Equiv.apply_symm_apply _ c)⟩
    · exact ⟨inr (inl ((D.nestEquiv E T).symm c)),
        congrArg (inr ∘ inl) (Equiv.apply_symm_apply _ c)⟩
    · exact ⟨inr (inr o), rfl⟩
  rw [D.inner_fillComponents_eq E g, D.comp_fillComponents_eq E g, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ComponentData.ext (Finset.ext fun b => ?_) rfl rfl
  simp only [Function.comp_apply, map_boundary, mem_comap_boundary, Finset.mem_image]
  constructor
  · intro hb
    obtain ⟨a, rfl⟩ := hsurj b
    exact ⟨a, hν a ▸ hb, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact (hν a).symm ▸ ha

end Canon.ArcCode
