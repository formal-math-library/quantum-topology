import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DottedDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FullyFaithful
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Discs

/-!
# The basis of dotted discs between smoothings with ends

Between any two smoothings the cobordisms with one disc on each boundary curve, each with at most
one dot, form a basis of the morphisms of dotted cobordisms: they span by the local relations, and
seen from their curves they are the basis of the case without ends. Each is homogeneous, of degree
the signed number of curves less the number of arcs of the source.
-/

set_option synthInstance.maxSize 1024

namespace Canon.BarNatan

open ComponentData Sum Cobordism LinkHomology CategoryTheory

variable {n : ℕ}

/-- The number of arcs of a smoothing. -/
def Smoothing.numArcs (S : Smoothing n) : ℕ :=
  (Finset.univ.filter fun i => i < S.arc i).card

variable {S T : Smoothing n}

/-- The labels on a boundary curve. -/
def curveAtoms (c : BoundaryCurve S T) : Finset (Atom S T) :=
  Finset.univ.filter fun a => curveLabel a = inl c

theorem image_curveAtoms (c : BoundaryCurve S T) :
    (curveAtoms c).image curveLabel = {inl c} := by
  obtain ⟨a, ha⟩ := exists_curveLabel_eq c
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_image.2 ⟨a, by simp [curveAtoms, ha], ha⟩,
    fun y hy => ?_⟩
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  simpa [curveAtoms] using hb

/-- A disc on a boundary curve, with `d` dots. -/
def curveDisc (c : BoundaryCurve S T) (d : ℕ) : ComponentData (Atom S T) :=
  ⟨curveAtoms c, 1 - ((walls (⟨curveAtoms c, 0, 0⟩ : ComponentData (Atom S T))).card / 2 : ℕ), d⟩

theorem walls_curveDisc_closed (c : BoundaryCurve S T) (d : ℕ) :
    ∀ i ∈ walls (curveDisc c d), S.arc i ∈ walls (curveDisc c d) ∧ T.arc i ∈ walls
        (curveDisc c d) := by
  intro i hi
  have h : ∀ j, S.arc i = j ∨ T.arc i = j → closureUnder S.arc T.arc j = closureUnder
      S.arc T.arc i :=
    fun j hj => by
      rw [← orbitSet_pair]
      exact (orbitSet_eq_iff).2 (.symm _ _ (.rel _ _ (by simpa [Step] using hj)))
  simp only [mem_walls, curveDisc, curveAtoms, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨by rw [← hi]; simp [curveLabel, h _ (.inl rfl)], by
    rw [← hi]; simp [curveLabel, h _ (.inr rfl)]⟩

theorem isSurface_curveDisc (c : BoundaryCurve S T) (d : ℕ) : (curveDisc c d).IsSurface := by
  refine ⟨walls_curveDisc_closed c d, 0, ?_⟩
  have hb : boundaryCircles (curveDisc c d) = 1 := by
    rw [← ComponentData.IsSurface.card_closeUp, ComponentData.closeUp]
    show ((curveAtoms c).image curveLabel).card = 1
    rw [image_curveAtoms, Finset.card_singleton]
  obtain ⟨m, hm⟩ := even_card_walls fun i hi => (walls_curveDisc_closed c d i hi).1
  have hw : walls (⟨curveAtoms c, 0, 0⟩ : ComponentData (Atom S T)) = walls (curveDisc c d) := rfl
  rw [hb, show (curveDisc c d).degree = 1 - ((walls (curveDisc c d)).card / 2 : ℕ)
      by rw [← hw]; rfl]
  omega

theorem closeUp_curveDisc (c : BoundaryCurve S T) (d : ℕ) :
    (curveDisc c d).closeUp = ⟨{inl c}, 1, d⟩ := by
  refine ComponentData.ext (image_curveAtoms c) ?_ rfl
  have h := (isSurface_curveDisc c d).two_mul_numArcs
  have hw : walls (⟨curveAtoms c, 0, 0⟩ : ComponentData (Atom S T)) = walls (curveDisc c d) := rfl
  show (curveDisc c d).degree + (curveDisc c d).numArcs = 1
  rw [show (curveDisc c d).degree = 1 - ((walls (curveDisc c d)).card / 2 : ℕ) by rw [← hw]; rfl]
  omega

namespace Cobordism

/-- The cobordism with one disc on each boundary curve, with `d c` dots on the disc at `c`. -/
def curveDiscs (d : BoundaryCurve S T → ℕ) : Cobordism S T where
  components := (Finset.univ : Finset (BoundaryCurve S T)).val.map fun c => curveDisc c (d c)
  countP_eq_one a := by
    obtain ⟨c, hc⟩ : ∃ c, curveLabel a = inl c := by
      rcases h : curveLabel a with c | c | i
      exacts [⟨c, rfl⟩, c.elim0, i.elim0]
    rw [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_eq_one]
    exact ⟨c, Finset.ext fun c' => by simp [curveDisc, curveAtoms, hc, eq_comm]⟩
  isSurface p hp := by
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hp
    exact isSurface_curveDisc c (d c)

theorem closeUp_curveDiscs (d : BoundaryCurve S T → ℕ) :
    (curveDiscs d).closeUp =
      (Cobordism.discs (S := Smoothing.ofCircles (BoundaryCurve S T)) (T := Smoothing.empty)
        (Sum.elim d Fin.elim0)) := by
  refine Cobordism.ext ?_
  show ((Finset.univ : Finset (BoundaryCurve S T)).val.map _).map ComponentData.closeUp =
    (Finset.univ : Finset (BoundaryCurve S T ⊕ Fin 0)).val.map _
  rw [Multiset.map_map, show (Finset.univ : Finset (BoundaryCurve S T ⊕ Fin 0)) =
    Finset.univ.map ⟨inl, inl_injective⟩ from Finset.ext fun x => by
      rcases x with x | x
      · simp
      · exact x.elim0, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => closeUp_curveDisc c (d c)

/-- Seen from its curves a cobordism of dotted discs is one. -/
theorem IsDottedDiscs.closeUp {f : Cobordism S T} (hf : f.IsDottedDiscs) :
    f.closeUp.IsDottedDiscs := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
  obtain ⟨⟨-, hb, hdeg⟩, hd⟩ := hf p hp
  have h₁ := (f.isSurface p hp).two_mul_numArcs
  refine ⟨isDisc_zero_iff.2 ⟨ComponentData.IsSurface.card_closeUp.trans hb, ?_⟩, hd⟩
  show p.degree + p.numArcs = 1
  omega

/-- The dots that stand for labels on the curves. -/
def labelDots (x : BoundaryCurve S T → KhovanovLabel) (c : BoundaryCurve S T) : ℕ :=
  if x c = .x then 0 else 1

/-- The dotted discs named by labels on the curves. -/
def labelledCurveDiscs (x : BoundaryCurve S T → KhovanovLabel) : Cobordism S T :=
  curveDiscs (labelDots x)

theorem closeUp_labelledCurveDiscs (x : BoundaryCurve S T → KhovanovLabel) :
    (labelledCurveDiscs x).closeUp =
      Cobordism.discs (S := Smoothing.ofCircles (BoundaryCurve S T)) (T := Smoothing.empty)
        (elementaryDots x Fin.elim0) := by
  refine (closeUp_curveDiscs _).trans (congrArg _ (funext fun c => ?_))
  rcases c with c | c
  · rfl
  · exact c.elim0

theorem isDottedDiscs_labelledCurveDiscs (x : BoundaryCurve S T → KhovanovLabel) :
    (labelledCurveDiscs x).IsDottedDiscs := by
  intro p hp
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hp
  refine ⟨⟨walls_curveDisc_closed c _, ?_, ?_⟩, ?_⟩
  · rw [← ComponentData.IsSurface.card_closeUp, closeUp_curveDisc]
    simp
  · have h := (isSurface_curveDisc c (labelDots x c)).two_mul_numArcs
    have h' := congrArg ComponentData.degree (closeUp_curveDisc c (labelDots x c))
    simp only [ComponentData.closeUp] at h'
    omega
  · show labelDots x c ≤ 1
    unfold labelDots
    split_ifs <;> omega

/-- Every cobordism of dotted discs is named by labels on its curves. -/
theorem exists_eq_labelledCurveDiscs {f : Cobordism S T} (hf : f.IsDottedDiscs) :
    ∃ x, f = labelledCurveDiscs x := by
  obtain ⟨x, y, hxy⟩ := exists_eq_discs hf.closeUp
  refine ⟨x, closeUp_injective (hxy.trans ?_)⟩
  rw [closeUp_labelledCurveDiscs, show y = Fin.elim0 from funext fun i => i.elim0]

/-- The degree of dotted discs: the signed number of curves less the arcs of the source. -/
theorem degree_labelledCurveDiscs (x : BoundaryCurve S T → KhovanovLabel) :
    (labelledCurveDiscs x).degree = -∑ c, (x c).degree - S.numArcs := by
  have h : ((labelledCurveDiscs x).closeUp.components.map ComponentData.degree).sum =
      Fintype.card (BoundaryCurve S T) := by
    rw [labelledCurveDiscs, Cobordism.closeUp, Multiset.map_map]
    show (Multiset.map _ ((Finset.univ : Finset (BoundaryCurve S T)).val.map _)).sum = _
    rw [Multiset.map_map]
    refine (congrArg Multiset.sum (Multiset.map_congr rfl fun c _ => (congrArg ComponentData.degree
      (closeUp_curveDisc c (labelDots x c)) :
        (curveDisc c (labelDots x c)).closeUp.degree = 1))).trans ?_
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_one]
    rfl
  rw [sum_degree_closeUp] at h
  have hd : ((((labelledCurveDiscs x).components.map ComponentData.dots).sum : ℕ) : ℤ) =
      ∑ c, (labelDots x c : ℤ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (congrArg Multiset.sum (Multiset.map_map _ _ _))
  rw [Cobordism.degree, hd]
  have hsum : ∑ c, ((x c).degree + 1 - 2 * (labelDots x c : ℤ)) = 0 :=
    Finset.sum_eq_zero fun c _ => by
      rcases hc : x c <;> simp [labelDots, hc, KhovanovLabel.degree]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_one] at hsum
  simp only [Smoothing.numArcs] at h ⊢
  linarith

end Cobordism

variable (k : Type*) [CommRing k] (S T)

/-- A morphism of dotted cobordisms seen from the boundary curves. -/
noncomputable def dottedCloseUp : LocalHom (dottedRelations k) S T →ₗ[k]
    LocalHom (dottedRelations k) (Smoothing.ofCircles (BoundaryCurve S T)) Smoothing.empty :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain k k Cobordism.closeUp) localSubmodule_le_comap_closeUp

variable {k S T}

theorem dottedCloseUp_localClass (f : Cobordism S T) :
    dottedCloseUp S T k (localClass _ f) = localClass _ f.closeUp := by
  simp [dottedCloseUp, localClass]

variable (k S T)

/-- The combination of dotted discs with given coefficients. -/
noncomputable def curveCombination : ((BoundaryCurve S T → KhovanovLabel) → k) →ₗ[k]
    LocalHom (dottedRelations k) S T :=
  Fintype.linearCombination k fun x => localClass _ (labelledCurveDiscs x)

theorem curveCombination_bijective : Function.Bijective (curveCombination S T k) := by
  refine ⟨fun a b h => funext fun x => ?_, ?_⟩
  · have key : ∀ a, dottedHomMap k _ _ (dottedCloseUp S T k (curveCombination S T k a))
        (Pi.single x 1) Fin.elim0 = a x := fun a => by
      have e : dottedCloseUp S T k (curveCombination S T k a) =
          discCombination k _ _ fun p => a p.1 := by
        rw [curveCombination, Fintype.linearCombination_apply, _root_.map_sum, discCombination,
          Fintype.linearCombination_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_smul, dottedCloseUp_localClass, closeUp_labelledCurveDiscs, Fintype.sum_unique]
        exact congrArg (fun t : Fin 0 → KhovanovLabel => a y • localClass (dottedRelations k)
          (Cobordism.discs (S := Smoothing.ofCircles (BoundaryCurve S T)) (T := Smoothing.empty)
            (elementaryDots (S := Smoothing.ofCircles (BoundaryCurve S T))
                (T := Smoothing.empty) y t)))
          (funext fun i => i.elim0)
      rw [e, dottedHomMap_discCombination]
    rw [← key a, h, key b]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← discSpan_eq_top (k := k) (S := S) (T := T),
      discSpan, Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨x, rfl⟩ := exists_eq_labelledCurveDiscs hf
    exact ⟨Pi.single x 1, by
      rw [curveCombination, Fintype.linearCombination_apply_single, one_smul]⟩

variable {S T}

/-- The dotted discs on the boundary curves as a basis of the morphisms. -/
noncomputable def curveBasis (X Y : DottedCob k n) :
    Module.Basis (BoundaryCurve X.smoothing Y.smoothing → KhovanovLabel) k (X ⟶ Y) :=
  Module.Basis.ofEquivFun
    (LinearEquiv.ofBijective (M₂ := X ⟶ Y) (curveCombination X.smoothing Y.smoothing k)
      (curveCombination_bijective _ _ k)).symm

variable {k}

theorem curveBasis_apply (X Y : DottedCob k n)
    (x : BoundaryCurve X.smoothing Y.smoothing → KhovanovLabel) :
    curveBasis k X Y x = DottedCob.ofCobordism (labelledCurveDiscs x) := by
  rw [curveBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  show curveCombination _ _ k (Pi.single x 1) = _
  rw [curveCombination, Fintype.linearCombination_apply_single, one_smul]

/-- A basis disc cobordism is homogeneous. -/
theorem curveBasis_mem_homogeneous (X Y : DottedCob k n)
    (x : BoundaryCurve X.smoothing Y.smoothing → KhovanovLabel) :
    curveBasis k X Y x ∈ DottedCob.homogeneous k
        (-∑ c, (x c).degree - X.smoothing.numArcs) X Y := by
  rw [curveBasis_apply, ← degree_labelledCurveDiscs x]
  exact DottedCob.ofCobordism_mem_homogeneous _

/-- A morphism of degree `d` only involves discs of degree `d`. -/
theorem curveBasis_repr_eq_zero {X Y : DottedCob k n} {d : ℤ} {f : X ⟶ Y}
    (hf : f ∈ DottedCob.homogeneous k d X Y)
    {x : BoundaryCurve X.smoothing Y.smoothing → KhovanovLabel}
    (hx : -∑ c, (x c).degree - X.smoothing.numArcs ≠ d) : (curveBasis k X Y).repr f x = 0 := by
  classical
  set B := curveBasis k X Y
  have h : ∑ y, (if -∑ c, (y c).degree - (X.smoothing.numArcs : ℤ) = d then B.repr f y
      else 0) • B y =
      f := by
    conv_rhs => rw [← (DottedCob.degreePart_of_mem hf (d := d)).trans (if_pos rfl), ← B.sum_repr f]
    erw [_root_.map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    erw [map_smul, DottedCob.degreePart_of_mem (curveBasis_mem_homogeneous X Y y)]
    split_ifs with hy
    · rfl
    · rw [zero_smul, smul_zero]
  have h' := congrArg (fun g => B.repr g x) h
  rw [B.repr_sum_self, if_neg hx] at h'
  exact h'.symm

end Canon.BarNatan
