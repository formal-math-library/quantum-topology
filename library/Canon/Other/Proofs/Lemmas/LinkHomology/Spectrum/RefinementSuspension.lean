import Canon.Other.Proofs.LinkHomology.Spectrum.Desuspension
import Canon.Other.Proofs.LinkHomology.Spectrum.Realization

/-!
# Suspending a spatial refinement

Multiplying every box by the unit interval turns a `k`-dimensional refinement into a
`(k + 1)`-dimensional one, and the homotopy colimit of its diagram is the reduced suspension of
that of the first.
-/

noncomputable section

namespace Canon

namespace LinkHomology

open scoped unitInterval
open Set

namespace Box

variable {k : ℕ}

/-- A box times the unit interval in a new first direction. -/
def thicken (B : Box k) : Box (k + 1) where
  lower := Fin.cons 0 B.lower
  upper := Fin.cons 1 B.upper
  lower_lt_upper i := by refine Fin.cases ?_ ?_ i <;> simp [B.lower_lt_upper]

theorem thicken_comp (B C : Box k) : thicken (B.comp C) = (thicken B).comp (thicken C) := by
  refine Box.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    refine Fin.cases ?_ ?_ j <;> simp [thicken, Box.comp]

theorem cons_mem_openSet_thicken {B : Box k} {s : ℝ} {p : Fin k → ℝ} :
    (Fin.cons s p : Fin (k + 1) → ℝ) ∈ (thicken B).openSet ↔
      (0 < s ∧ s < 1) ∧ p ∈ B.openSet := by
  simp [openSet, thicken, Fin.forall_fin_succ]

theorem normalize_thicken (B : Box k) (s : ℝ) (p : Fin k → ℝ) :
    (thicken B).normalize (Fin.cons s p) = Fin.cons s (B.normalize p) := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [normalize, thicken]

theorem continuous_thicken : Continuous (thicken : Box k → Box (k + 1)) := by
  refine continuous_induced_rng.2 ((continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_))
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa [thicken] using continuous_const
    · simpa [thicken, Function.comp_def] using (continuous_apply j).comp continuous_lower
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa [thicken] using continuous_const
    · simpa [thicken, Function.comp_def] using (continuous_apply j).comp continuous_upper

end Box

namespace BoxSpace

variable {k : ℕ} {A X : Type} {s : A → X}

/-- All boxes of a family times the unit interval. -/
def thicken (e : BoxSpace k s) : BoxSpace (k + 1) s :=
  ⟨fun a => (e.box a).thicken,
    fun a => (Box.toSet_subset_unit_iff _).2 fun i => by
      have h := (Box.toSet_subset_unit_iff _).1 (e.subset_unit a)
      refine Fin.cases ?_ ?_ i <;> simp [Box.thicken, h],
    fun a a' hne hs => disjoint_left.2 fun p hp hp' => disjoint_left.1 (e.disjoint a a' hne hs)
      (show Fin.tail p ∈ (e.box a).toSet from
        fun i => by simpa [Box.thicken, Fin.tail] using hp i.succ)
      (fun i => by simpa [Box.thicken, Fin.tail] using hp' i.succ)⟩

theorem box_thicken (e : BoxSpace k s) (a : A) : e.thicken.box a = (e.box a).thicken := rfl

theorem continuous_thicken : Continuous (thicken : BoxSpace k s → BoxSpace (k + 1) s) :=
  isInducing_box.continuous_iff.2 (continuous_pi fun a =>
    Box.continuous_thicken.comp (continuous_box a))

end BoxSpace

namespace SphereWedge

variable {k : ℕ} {X Y A : Type}

/-- A point of a wedge of `k`-spheres at height `s`, in the wedge of `(k + 1)`-spheres. -/
def atHeight (s : I) : SphereWedge k X → SphereWedge (k + 1) X :=
  Quot.lift (Sum.elim (fun z : Σ _ : X, Fin k → I => mk z.1 (Fin.cons s z.2)) fun _ => base) (by
    rintro _ _ ⟨z, rfl, rfl, i, hi⟩
    exact mk_eq_base ⟨i.succ, by simpa using hi⟩)

theorem atHeight_end {s : I} (hs : s = 0 ∨ s = 1) (z : SphereWedge k X) :
    atHeight s z = base := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with z | u
    · exact mk_eq_base ⟨0, by simpa using hs⟩
    · rfl

theorem continuous_atHeight :
    Continuous fun q : I × SphereWedge k X => atHeight q.1 q.2 := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have h : (fun q : I × ((Σ _ : X, Fin k → I) ⊕ PUnit.{1}) => atHeight q.1 (Quot.mk _ q.2)) =
      Sum.elim ((fun w : Σ _ : X, (Fin k → I) × I => (mk w.1 (Fin.cons w.2.2 w.2.1) :
        SphereWedge (k + 1) X)) ∘ Homeomorph.sigmaProdDistrib ∘ Homeomorph.prodComm I _)
        (fun _ : I × PUnit.{1} => base) ∘ Homeomorph.prodSumDistrib := by
    funext ⟨s, z⟩
    rcases z with z | z <;> rfl
  rw [h]
  refine Continuous.comp ?_ (Homeomorph.continuous _)
  refine continuous_sumElim.2 ⟨?_, continuous_const⟩
  refine Continuous.comp ?_ ((Homeomorph.continuous _).comp (Homeomorph.continuous _))
  exact continuous_sigma fun x => (continuous_mk x).comp
    (continuous_pi fun i => by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop)

theorem exists_atHeight (z : SphereWedge (k + 1) X) :
    ∃ (s : I) (w : SphereWedge k X), atHeight s w = z := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨x, p⟩ | u
    · exact ⟨p 0, mk x (Fin.tail p), congrArg (mk x) (Fin.cons_self_tail p)⟩
    · exact ⟨0, base, rfl⟩

/-- A thickened box map does not move the height. -/
theorem boxMap_thicken {s : A → X} (t : A → Y) (e : BoxSpace k s) (u : I) (z : SphereWedge k X) :
    boxMap t e.thicken (atHeight u z) = atHeight u (boxMap t e z) := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨x, p⟩ | w
    swap
    · rfl
    show boxMapAux t e.thicken x (Fin.cons u p) = atHeight u (boxMapAux t e x p)
    have hcoe : (fun i => ((Fin.cons u p : Fin (k + 1) → I) i : ℝ)) =
        Fin.cons (u : ℝ) (fun i => (p i : ℝ)) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp
    by_cases hu : u = 0 ∨ u = 1
    · rw [atHeight_end hu]
      exact boxMapAux_boundary t _ ⟨0, by simpa using hu⟩
    have hu' : 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
      rw [not_or] at hu
      exact ⟨lt_of_le_of_ne u.2.1 fun h => hu.1 (Subtype.ext h.symm),
        lt_of_le_of_ne u.2.2 fun h => hu.2 (Subtype.ext h)⟩
    by_cases h : ∃ a, s a = x ∧ (fun i => (p i : ℝ)) ∈ (e.box a).openSet
    · obtain ⟨a, ha, hp⟩ := h
      have hp' : (fun i => ((Fin.cons u p : Fin (k + 1) → I) i : ℝ)) ∈
          (e.thicken.box a).openSet := by
        rw [hcoe, BoxSpace.box_thicken]
        exact Box.cons_mem_openSet_thicken.2 ⟨hu', hp⟩
      rw [boxMapAux_of_mem t e ha (openSet_subset_toSet _ hp),
        boxMapAux_of_mem t _ ha (openSet_subset_toSet _ hp'), BoxSpace.box_thicken, hcoe,
        Box.normalize_thicken]
      refine congrArg (mk (t a)) (funext fun i => ?_)
      refine Fin.cases ?_ ?_ i <;> simp
    · rw [boxMapAux, boxMapAux, dif_neg h, dif_neg]
      · rfl
      · rintro ⟨a, ha, hp⟩
        rw [hcoe, BoxSpace.box_thicken] at hp
        exact h ⟨a, ha, (Box.cons_mem_openSet_thicken.1 hp).2⟩

/-- A point of the wedge of `(k + 1)`-spheres read as a height and the image of the point below
it, in the reduced suspension of the target of a based map. -/
def descend {R : Type} [TopologicalSpace R] {r₀ : R} (g : SphereWedge k X → R) (hg : g base = r₀) :
    SphereWedge (k + 1) X → IteratedSuspension 1 R r₀ :=
  Quot.lift (Sum.elim (fun z => Quot.mk _ (.inl (g (mk z.1 (Fin.tail z.2)), fun _ => z.2 0)))
      fun _ => IteratedSuspension.base 1 R r₀) (by
    rintro _ _ ⟨z, rfl, rfl, i, hi⟩
    refine Quot.sound ⟨_, rfl, rfl, ?_⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact .inr ⟨0, hi⟩
    · exact .inl (by rw [mk_eq_base ⟨j, hi⟩, hg]))

theorem descend_atHeight {R : Type} [TopologicalSpace R] {r₀ : R} (g : SphereWedge k X → R)
    (hg : g base = r₀) (s : I) (z : SphereWedge k X) :
    descend g hg (atHeight s z) = Quot.mk _ (.inl (g z, fun _ => s)) := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨x, p⟩ | w
    · exact congrArg (fun q => (Quot.mk _ (Sum.inl (g (mk x q), fun _ => s)) :
        IteratedSuspension 1 R r₀)) (Fin.tail_cons (α := fun _ => I) s p)
    · exact (Quot.sound ⟨_, rfl, rfl, .inl hg⟩).symm

theorem continuous_descend {T R : Type} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace R] {r₀ : R} {g : T → SphereWedge k X → R} (hg : ∀ τ, g τ base = r₀)
    (hcont : Continuous fun q : T × SphereWedge k X => g q.1 q.2) :
    Continuous fun q : T × SphereWedge (k + 1) X => descend (g q.1) (hg q.1) q.2 := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have h : (fun q : T × ((Σ _ : X, Fin (k + 1) → I) ⊕ PUnit.{1}) =>
      descend (g q.1) (hg q.1) (Quot.mk _ q.2)) =
      Sum.elim ((fun w : Σ _ : X, (Fin (k + 1) → I) × T => (Quot.mk _
          (.inl (g w.2.2 (mk w.1 (Fin.tail w.2.1)), fun _ => w.2.1 0)) :
            IteratedSuspension 1 R r₀)) ∘ Homeomorph.sigmaProdDistrib ∘ Homeomorph.prodComm T _)
        (fun _ : T × PUnit.{1} => IteratedSuspension.base 1 R r₀) ∘ Homeomorph.prodSumDistrib := by
    funext ⟨τ, z⟩
    rcases z with z | z <;> rfl
  rw [h]
  refine Continuous.comp ?_ (Homeomorph.continuous _)
  refine continuous_sumElim.2 ⟨?_, continuous_const⟩
  refine Continuous.comp ?_ ((Homeomorph.continuous _).comp (Homeomorph.continuous _))
  exact continuous_sigma fun x => continuous_quot_mk.comp (continuous_inl.comp
    ((hcont.comp (continuous_snd.prodMk ((continuous_mk x).comp (continuous_pi fun i =>
      (continuous_apply i.succ).comp continuous_fst)))).prodMk
        (continuous_pi fun _ => (continuous_apply 0).comp continuous_fst)))

end SphereWedge

namespace SpatialRefinement

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (r : SpatialRefinement F k)

/-- The refinement with all boxes times the unit interval. -/
def suspend : SpatialRefinement F (k + 1) where
  boxes hc := ⟨fun t => (r.boxes hc t).thicken,
    BoxSpace.continuous_thicken.comp (r.boxes hc).continuous⟩
  boxes_one hc i t ht a := congrArg Box.thicken (r.boxes_one hc i t ht a)
  boxes_zero hc i t ht a b hab :=
    (congrArg Box.thicken (r.boxes_zero hc i t ht a b hab)).trans (Box.thicken_comp _ _)

/-- A point of the extended diagram at height `s` in that of the suspended refinement. -/
def raise (s : I) : ∀ x : CubePlus n, r.diagram.space x → r.suspend.diagram.space x
  | some _ => SphereWedge.atHeight s
  | none => fun _ => PUnit.unit

theorem raise_base (s : I) (x : CubePlus n) :
    r.raise s x (r.diagram.base x) = r.suspend.diagram.base x := by
  rcases x with - | v <;> rfl

theorem raise_end {s : I} (hs : s = 0 ∨ s = 1) (x : CubePlus n) (p : r.diagram.space x) :
    r.raise s x p = r.suspend.diagram.base x := by
  rcases x with - | v
  · rfl
  · exact SphereWedge.atHeight_end hs p

theorem exists_raise (x : CubePlus n) (q : r.suspend.diagram.space x) :
    ∃ s p, r.raise s x p = q := by
  rcases x with - | v
  · exact ⟨0, PUnit.unit, rfl⟩
  · exact SphereWedge.exists_atHeight q

theorem raise_map {x y : CubePlus n} {m : ℕ} {c : Fin m → CubePlus n} (hc : IsChainBetween x c y)
    (t : Fin m → I) (s : I) (p : r.diagram.space x) :
    r.suspend.diagram.map hc (t, r.raise s x p) = r.raise s y (r.diagram.map hc (t, p)) := by
  rcases y with - | w
  · rfl
  rcases x with - | u
  · exact absurd hc.1 CubePlus.not_lt_star
  exact SphereWedge.boxMap_thicken _ _ s p

theorem continuous_raise (x : CubePlus n) :
    Continuous fun q : I × r.diagram.space x => r.raise q.1 x q.2 := by
  rcases x with - | v
  · exact @continuous_const _ _ (_) (_) PUnit.unit
  · exact SphereWedge.continuous_atHeight

/-- A cell of the realisation. -/
def cell (C : ChainBelow (CubePlus n)) (t : Fin C.length → I) (p : r.diagram.space C.top) :
    r.Realization :=
  Quot.mk _ (.inl ⟨C, t, p⟩)

theorem cell_base (C : ChainBelow (CubePlus n)) (t : Fin C.length → I) :
    r.cell C t (r.diagram.base C.top) = Realization.basePoint r :=
  Quot.sound (.inr (.inr ⟨C, t, rfl, rfl⟩))

/-- A point of the suspended diagram read as a height and a point over which a map is defined,
in the reduced suspension of the target of the map. -/
def lowerPoint : ∀ (x : CubePlus n) (g : r.diagram.space x → r.Realization),
    g (r.diagram.base x) = Realization.basePoint r →
    r.suspend.diagram.space x → IteratedSuspension 1 r.Realization (Realization.basePoint r)
  | none, _, _ => fun _ => IteratedSuspension.base 1 _ _
  | some _, g, hg => SphereWedge.descend g hg

theorem lowerPoint_raise (x : CubePlus n) (g : r.diagram.space x → r.Realization)
    (hg : g (r.diagram.base x) = Realization.basePoint r) (s : I) (p : r.diagram.space x) :
    r.lowerPoint x g hg (r.raise s x p) = Quot.mk _ (.inl (g p, fun _ => s)) := by
  rcases x with - | v
  · exact (Quot.sound ⟨_, rfl, rfl, .inl hg⟩).symm
  · exact SphereWedge.descend_atHeight g hg s p

theorem continuous_lowerPoint {T : Type} [TopologicalSpace T] [LocallyCompactSpace T]
    (x : CubePlus n) {g : T → r.diagram.space x → r.Realization}
    (hg : ∀ τ, g τ (r.diagram.base x) = Realization.basePoint r)
    (hcont : Continuous fun q : T × r.diagram.space x => g q.1 q.2) :
    Continuous fun q : T × r.suspend.diagram.space x => r.lowerPoint x (g q.1) (hg q.1) q.2 := by
  rcases x with - | v
  · exact @continuous_const _ _ (_) (_) _
  · exact SphereWedge.continuous_descend hg hcont

/-- The map from the suspension of the realisation to the realisation of the suspended
refinement. -/
def suspensionToRealization :
    C(IteratedSuspension 1 r.Realization (Realization.basePoint r), r.suspend.Realization) := by
  let f : r.Realization → I → r.suspend.Realization := fun z s => Quot.lift
    (Sum.elim (fun w => r.suspend.cell w.1 w.2.1 (r.raise s w.1.top w.2.2))
      fun _ => Realization.basePoint r.suspend)
    (by
      rintro _ _ (⟨x, m, c, h₁, h₂, i, t, p, ht, rfl, rfl⟩ | ⟨C, i, t, p, ht, rfl, rfl⟩ |
        ⟨C, t, rfl, rfl⟩)
      · exact Quot.sound (.inl ⟨x, m, c, h₁, h₂, i, t, _, ht, rfl, rfl⟩)
      · exact (Quot.sound (.inr (.inl ⟨C, i, t, _, ht, rfl, rfl⟩))).trans
          (congrArg (r.suspend.cell _ _) (r.raise_map _ _ s p))
      · exact (congrArg (r.suspend.cell C t) (r.raise_base s _)).trans (r.suspend.cell_base C t))
    z
  have hf : Continuous fun q : r.Realization × I => f q.1 q.2 := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
    have h : (fun q : r.diagram.Cells × I => f (Quot.mk _ q.1) q.2) =
        Sum.elim ((fun w : Σ C : ChainBelow (CubePlus n),
            ((Fin C.length → I) × r.diagram.space C.top) × I =>
          r.suspend.cell w.1 w.2.1.1 (r.raise w.2.2 w.1.top w.2.1.2)) ∘
            Homeomorph.sigmaProdDistrib)
          (fun _ : PUnit.{1} × I => Realization.basePoint r.suspend) ∘
            Homeomorph.sumProdDistrib := by
      funext ⟨z, s⟩
      rcases z with z | z <;> rfl
    rw [h]
    refine Continuous.comp ?_ (Homeomorph.continuous _)
    refine continuous_sumElim.2 ⟨?_, continuous_const⟩
    refine Continuous.comp ?_ (Homeomorph.continuous _)
    exact continuous_sigma fun C => continuous_quot_mk.comp (continuous_inl.comp
      ((@continuous_sigmaMk _ (fun C : ChainBelow (CubePlus n) =>
        (Fin C.length → I) × r.suspend.diagram.space C.top) _ C).comp
          ((continuous_fst.comp continuous_fst).prodMk ((r.continuous_raise C.top).comp
            (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))))
  refine ⟨Quot.lift (Sum.elim (fun z => f z.1 (z.2 0))
    fun _ => Realization.basePoint r.suspend) ?_, ?_⟩
  · rintro _ _ ⟨⟨z, u⟩, rfl, rfl, h⟩
    show f z (u 0) = Realization.basePoint r.suspend
    rcases h with rfl | ⟨i, hi⟩
    · rfl
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      induction z using Quot.ind with
      | mk z =>
        rcases z with ⟨C, t, p⟩ | w
        · exact (congrArg (r.suspend.cell C t) (r.raise_end hi _ p)).trans
            (r.suspend.cell_base C t)
        · rfl
  · exact continuous_quot_lift _ (continuous_sumElim.2
      ⟨hf.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)),
          continuous_const⟩)

/-- The map back from the realisation of the suspended refinement. -/
def realizationToSuspension :
    C(r.suspend.Realization, IteratedSuspension 1 r.Realization (Realization.basePoint r)) := by
  refine ⟨Quot.lift (Sum.elim (fun w => r.lowerPoint w.1.top (r.cell w.1 w.2.1)
    (r.cell_base w.1 w.2.1) w.2.2) fun _ => IteratedSuspension.base 1 _ _) ?_, ?_⟩
  · rintro _ _ (⟨x, m, c, h₁, h₂, i, t, q, ht, rfl, rfl⟩ | ⟨C, i, t, q, ht, rfl, rfl⟩ |
      ⟨C, t, rfl, rfl⟩)
    · obtain ⟨s, p, rfl⟩ := r.exists_raise x q
      show r.lowerPoint x _ _ (r.raise s x p) = r.lowerPoint x _ _ (r.raise s x p)
      refine (r.lowerPoint_raise x _ _ s p).trans (Eq.trans ?_ (r.lowerPoint_raise x _ _ s p).symm)
      exact congrArg (fun z => Quot.mk _ (Sum.inl (z, fun _ => s)))
        (Quot.sound (.inl ⟨x, m, c, h₁, h₂, i, t, p, ht, rfl, rfl⟩))
    · obtain ⟨s, p, rfl⟩ := r.exists_raise C.top q
      show r.lowerPoint C.top _ _ (r.raise s C.top p) =
        r.lowerPoint (C.drop i).top _ _ (r.suspend.diagram.map _ (_, r.raise s C.top p))
      refine (r.lowerPoint_raise C.top _ _ s p).trans (Eq.trans ?_
        (congrArg (r.lowerPoint (C.drop i).top _ _) (r.raise_map _ _ s p)).symm)
      refine Eq.trans ?_ (r.lowerPoint_raise (C.drop i).top _ _ s _).symm
      exact congrArg (fun z => Quot.mk _ (Sum.inl (z, fun _ => s)))
        (Quot.sound (.inr (.inl ⟨C, i, t, p, ht, rfl, rfl⟩)))
    · show r.lowerPoint C.top _ _ (r.suspend.diagram.base C.top) = IteratedSuspension.base 1 _ _
      rw [← r.raise_base 0, r.lowerPoint_raise]
      exact Quot.sound ⟨_, rfl, rfl, .inr ⟨0, .inl rfl⟩⟩
  · refine continuous_quot_lift _ (continuous_sumElim.2 ⟨continuous_sigma fun C => ?_,
      continuous_const⟩)
    exact r.continuous_lowerPoint C.top (r.cell_base C) (continuous_quot_mk.comp
      (continuous_inl.comp (@continuous_sigmaMk _ (fun C : ChainBelow (CubePlus n) =>
        (Fin C.length → I) × r.diagram.space C.top) _ C)))

/-- The realisation of the suspended refinement is the reduced suspension of the
realisation. -/
def suspensionRealization :
    IteratedSuspension 1 r.Realization (Realization.basePoint r) ≃ₜ r.suspend.Realization where
  toFun := r.suspensionToRealization
  invFun := r.realizationToSuspension
  left_inv := Quot.ind (by
    rintro (⟨z, u⟩ | w)
    · induction z using Quot.ind with
      | mk z =>
        rcases z with ⟨C, t, p⟩ | w
        · exact (r.lowerPoint_raise C.top (r.cell C t) (r.cell_base C t) (u 0) p).trans
            (congrArg (fun v => Quot.mk _ (Sum.inl (r.cell C t p, v)))
              (funext fun i => congrArg u (Subsingleton.elim 0 i)))
        · exact (Quot.sound ⟨_, rfl, rfl, .inl rfl⟩).symm
    · rfl)
  right_inv := Quot.ind (by
    rintro (⟨C, t, q⟩ | w)
    · obtain ⟨s, p, rfl⟩ := r.exists_raise C.top q
      exact congrArg r.suspensionToRealization
        (r.lowerPoint_raise C.top (r.cell C t) (r.cell_base C t) s p)
    · rfl)
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

theorem suspensionRealization_base :
    r.suspensionRealization (IteratedSuspension.base 1 _ (Realization.basePoint r)) =
      Realization.basePoint r.suspend :=
  rfl

end SpatialRefinement

end LinkHomology

end Canon

end
