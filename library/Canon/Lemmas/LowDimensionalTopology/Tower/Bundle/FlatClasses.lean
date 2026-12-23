/-
The defect of some components of the base of the parallel cells.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ComponentDefect
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatCounts

/-!
# Classes of band ends over some components of the base

The ends over a component of the base lie in two classes of polygons on the band ends at most,
and the polygons of such a class are over the component, over one with a special cell or in cells
that are no rooms.  So a bound for the defect of each class bounds the defect of some components
of the base by their number and the tetrahedra, whatever the other components are.

## Main definitions and results

* `LowDimensionalTopology.Tower.RoomFlag.endClass`: the class of the polygon at an end over a flag.
* `LowDimensionalTopology.Tower.classFaces`: the faces on band ends in the polygons of one class.
* `LowDimensionalTopology.Tower.defectOn_le`: the defect of some components of the base.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {x : τ × Fin 10 → ℕ} {N : ℕ} {V : τ → Fin 4 → Fin N}

/-- The faces of a kind on band ends in the polygons of one class. -/
def classFaces (C : EndClass V x) (k : Fin 3) : Set (Finset (Fin N → ℝ)) :=
  {E ∈ endFaces V x k | ∃ D : endFaces V x 2, Quotient.mk _ D = C ∧ E ⊆ D.1}

/-- Two ends to an element. -/
private theorem ncard_prod_bool {α : Type*} (s : Set α) :
    (s ×ˢ (univ : Set Bool)).ncard = 2 * s.ncard := by
  simp [ncard_prod, mul_comm]

variable (h : IsLabelledNumbers V x)
include h

/-- The class of the polygon at an end over a flag. -/
def RoomFlag.endClass (φ : RoomFlag x) (b : Bool) : EndClass V x :=
  Quotient.mk _ ⟨_, overFace_mem_endFaces h φ 2 b⟩

variable {cells : List (List (List ℕ × List ℕ))} {point : List ℕ → Fin N → ℝ}
  {code : ∀ p : Σ t, Position x t, Fin 4 ⊕ PositionSide p.2 → ℕ}

variable (htwo : IsTriangleAtMostTwo V)
include htwo

/-- Flags with one cell have one pair of classes and faces at the ends over it. -/
theorem RoomFlag.range_ends_eq {k : Fin 3} {φ ψ : RoomFlag x}
    (hs : (baseSurface h htwo).SameCell k φ ψ) :
    range (fun b => (φ.endClass h b, φ.overFace V k (some b))) =
      range fun b => (ψ.endClass h b, ψ.overFace V k (some b)) := by
  induction hs with
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'
  | rel a c hab =>
    have hsame : c.room = a.room → c.midSet V k = a.midSet V k →
        range (fun b => (a.endClass h b, a.overFace V k (some b))) =
          range fun b => (c.endClass h b, c.overFace V k (some b)) := fun g g' =>
      congrArg range (funext fun b => Prod.ext (congrArg (Quotient.mk _) (Subtype.ext
        (RoomFlag.overFace_eq_of_midSet_eq h g (RoomFlag.midSet_two_eq g) _)).symm)
        (RoomFlag.overFace_eq_of_midSet_eq h g g' _).symm)
    rcases hab with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · refine hsame rfl ?_
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
      exacts [absurd rfl hk, a.midSet_one_changeVertex, RoomFlag.midSet_two_eq rfl]
    · refine hsame rfl ?_
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
      exacts [rfl, absurd rfl hk, RoomFlag.midSet_two_eq rfl]
    · have hε : Surjective (xor (a.turn h)) := fun b => ⟨xor (a.turn h) b, by simp⟩
      rw [← hε.range_comp fun b => (a.endClass h b, a.overFace V k (some b))]
      refine congrArg range (funext fun b => Prod.ext ?_ (a.overFace_across h hk (some b)).symm)
      have hle : ∀ b, Bundle.IsBelow (1, some b) (2, some b) := fun b =>
        ⟨(by decide : (1 : Fin 3) ≤ 2), .inr rfl⟩
      refine (Quotient.sound (Relation.EqvGen.rel _ _ ⟨(a.across V).overFace V 1 (some b),
        overFace_mem_endFaces h _ 1 b, ?_, ?_⟩)).symm
      · exact (a.across V).overFace_mono (hle b)
      · rw [a.overFace_across h (by decide)]
        exact a.overFace_mono (hle _)

/-- Flags in one component have one pair of classes at the ends. -/
theorem RoomFlag.range_endClass_eq {φ ψ : RoomFlag x}
    (hs : (baseSurface h htwo).componentOf φ = (baseSurface h htwo).componentOf ψ) :
    range (φ.endClass h) = range (ψ.endClass h) := by
  have step : ∀ {k} {φ ψ : RoomFlag x}, (baseSurface h htwo).SameCell k φ ψ →
      range (φ.endClass h) = range (ψ.endClass h) := fun g => by
    have := congrArg (Prod.fst '' ·) (RoomFlag.range_ends_eq h htwo g)
    simpa only [← range_comp] using! this
  have hg : Relation.EqvGen (· = ·) (range (φ.endClass h)) (range (ψ.endClass h)) :=
    (baseSurface h htwo).of_componentOf_eq (g := fun a => range (a.endClass h)) (r := (· = ·))
      (fun a => .rel _ _ (step (k := 2) (.rel _ _ (.inl ⟨by decide, rfl⟩))))
      (fun a => .rel _ _ (step (k := 2) (.rel _ _ (.inr (.inl ⟨by decide, rfl⟩)))))
      (fun a => .rel _ _ (step (k := 1) (.rel _ _ (.inr (.inr ⟨by decide, rfl⟩))))) hs
  exact eq_equivalence.eqvGen_iff.1 hg

variable [Fintype τ]

/-- The polygons at the ends over an edge are in the two classes of its component. -/
theorem two_mul_ncard_cellsOn_one_le (K : Set (baseSurface h htwo).Component)
    (S : Finset (EndClass V x))
    (hS : ∀ φ b, (baseSurface h htwo).componentOf φ ∈ K → φ.endClass h b ∈ S) :
    2 * ((baseSurface h htwo).cellsOn 1 K).ncard ≤ ∑ C ∈ S, (classFaces C 1).ncard := by
  refine le_trans ?_ (Finset.set_ncard_biUnion_le _ _)
  rw [← ncard_prod_bool]
  refine ncard_le_ncard_of_injOn _ ?_ (edgeEnd_injective h htwo).injOn
    ((endFaces_finite (V := V) (x := x) 1).subset (iUnion₂_subset fun _ _ _ g => g.1))
  rintro ⟨c, b⟩ ⟨⟨φ, hφ, rfl⟩, -⟩
  set ψ : RoomFlag x := Quotient.out ((baseSurface h htwo).cellOf 1 φ)
  have hψ : (baseSurface h htwo).componentOf ψ = (baseSurface h htwo).componentOf φ :=
    Bundle.FlagSurface.componentOf_eq (Quotient.out_eq ((baseSurface h htwo).cellOf 1 φ))
  exact mem_iUnion₂.2 ⟨ψ.endClass h b, hS ψ b (mem_of_eq_of_mem hψ hφ),
    overFace_mem_endFaces h ψ 1 b, ⟨_, overFace_mem_endFaces h ψ 2 b⟩, rfl,
    ψ.overFace_mono ⟨(by decide : (1 : Fin 3) ≤ 2), .inr rfl⟩⟩

variable (hl : IsCellListing positionSides positionPoint
  (fun a : Σ t, Position x t => placeMap V a.1) cells point code) (hlink : IsEdgeLinked V)
include hl hlink

/-- The faces in the classes over components with all special flags are over the components or
in cells that are no rooms. -/
theorem sum_ncard_classFaces_le (k : Fin 3) {K : Set (baseSurface h htwo).Component}
    (hK : ∀ φ j, (baseLabels hl h htwo).IsSpecial (chainList cells).2 j φ →
      (baseSurface h htwo).componentOf φ ∈ K)
    (S : Finset (EndClass V x))
    (hS : ∀ C ∈ S, ∃ φ b, (baseSurface h htwo).componentOf φ ∈ K ∧ φ.endClass h b = C) :
    ∑ C ∈ S, (classFaces C k).ncard ≤
      2 * ((baseSurface h htwo).cellsOn k K).ncard + S.card * (2 ^ 25 * Fintype.card τ) := by
  classical
  have hfin : ∀ C : EndClass V x, (classFaces C k).Finite := fun C =>
    (endFaces_finite (V := V) (x := x) k).subset fun _ g => g.1
  set F := fun C => (hfin C).toFinset.image (Prod.mk C)
  have hsum : ∑ C ∈ S, (classFaces C k).ncard = (S.biUnion F).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun C _ => by
        rw [Finset.card_image_of_injective _ (Prod.mk_right_injective C),
          ← ncard_eq_toFinset_card _ (hfin C)]
    · intro C _ C' _ hne
      simp only [Function.onFun, F, Finset.disjoint_left, Finset.mem_image]
      rintro _ ⟨E, -, rfl⟩ ⟨E', -, g⟩
      exact hne (congrArg Prod.fst g).symm
  let g : (baseSurface h htwo).Cell k × Bool → EndClass V x × Finset (Fin N → ℝ) := fun a =>
    ((Quotient.out a.1 : RoomFlag x).endClass h a.2,
      (Quotient.out a.1 : RoomFlag x).overFace V k (some a.2))
  have hsub : (S.biUnion F : Set (EndClass V x × Finset (Fin N → ℝ))) ⊆
      g '' ((baseSurface h htwo).cellsOn k K ×ˢ univ) ∪ (S : Set _) ×ˢ coreFaces V x := by
    intro q hq
    obtain ⟨C, hC, E, hE, rfl⟩ : ∃ C ∈ S, ∃ E ∈ classFaces C k, (C, E) = q := by simpa [F] using hq
    obtain ⟨⟨⟨d, hd⟩, -, hcard⟩, D, rfl, hED⟩ := hE
    rcases exists_overFace_of_mem_endFaces h D.2 with ⟨c, hc, hcf⟩ | ⟨φ, b, e⟩
    · obtain ⟨S', -, hS'⟩ := hcf
      exact .inr ⟨hC, c, hc, h.isCellFamily.isFaceOf_of_subset hd fun y hy =>
        (h.isCellFamily.mem_of_mem_faceSet (S := S') (hS'.symm.subset (hED hy))).2⟩
    obtain ⟨S', -, hS'⟩ := φ.isFaceOf_overFace h 2 (some b)
    obtain ⟨χ, hχ, k', l, rfl⟩ := exists_overFace_of_isFaceOf h φ.room
      (h.isCellFamily.isFaceOf_of_subset hd fun y hy =>
        (h.isCellFamily.mem_of_mem_faceSet (S := S') (hS'.symm.subset (e ▸ hED hy))).2)
    rw [card_faceSupport_overFace h] at hcard
    obtain rfl : k' = k := Fin.ext (by omega)
    have e' : D.1 = χ.overFace V 2 (some b) := e.trans
      (RoomFlag.overFace_eq_of_midSet_eq h hχ.symm (RoomFlag.midSet_two_eq hχ.symm) _)
    obtain rfl : l = some b :=
      (χ.isBelow_of_overFace_subset h (e' ▸ hED)).2.resolve_left (Option.some_ne_none b)
    have hclass : χ.endClass h b = Quotient.mk _ D :=
      congrArg (Quotient.mk _) (Subtype.ext e'.symm)
    obtain ⟨φ', b', hφ', hφC⟩ := hS _ hC
    have hχK : (baseSurface h htwo).componentOf χ ∈ K := by
      by_contra hno
      refine hno (mem_of_eq_of_mem (component_eq_of_endClass_eq hl h htwo hlink ?_
        (hclass.trans hφC.symm)) hφ')
      exact fun ⟨χ', ⟨j, hj⟩, e''⟩ => hno (mem_of_eq_of_mem e''.symm (hK χ' j hj))
    set c := (baseSurface h htwo).cellOf k' χ
    have hr := RoomFlag.range_ends_eq h htwo (φ := χ) (ψ := Quotient.out c) (k := k')
      ((baseSurface h htwo).cellOf_eq_iff.1 (Quotient.out_eq c).symm)
    obtain ⟨b₀, hb₀⟩ := hr ▸ mem_range_self (f := fun b =>
      (χ.endClass h b, χ.overFace V k' (some b))) b
    exact .inl ⟨(c, b₀), ⟨⟨χ, hχK, rfl⟩, mem_univ _⟩, hb₀.trans (by rw [hclass])⟩
  rw [hsum, ← ncard_coe_finset]
  refine (ncard_le_ncard hsub (((toFinite _).image g).union
    (S.finite_toSet.prod ncard_coreFaces_le.1))).trans ((ncard_union_le _ _).trans
      (Nat.add_le_add ((ncard_image_le (toFinite _)).trans ?_) ?_))
  · rw [ncard_prod_bool]
  · rw [ncard_prod, ncard_coe_finset]
    exact Nat.mul_le_mul_left _ ncard_coreFaces_le.2

variable {B₀ : ℕ} (hD : ∀ C : EndClass V x,
  ((classFaces C 1).ncard - ((classFaces C 0).ncard : ℤ) -
    {D : endFaces V x 2 | Quotient.mk _ D = C}.ncard).natAbs ≤ B₀)
include hD

/-- **The defect of components with all special flags is bounded by their number.** -/
theorem defectOn_le_of_special {K : Set (baseSurface h htwo).Component}
    (hK : ∀ φ k, (baseLabels hl h htwo).IsSpecial (chainList cells).2 k φ →
      (baseSurface h htwo).componentOf φ ∈ K) :
    (baseSurface h htwo).defectOn K ≤ K.ncard * (B₀ + 2 ^ 26 * Fintype.card τ) := by
  classical
  set S := (toFinite ((fun q : RoomFlag x × Bool => q.1.endClass h q.2) ''
    {q | (baseSurface h htwo).componentOf q.1 ∈ K})).toFinset
  have hmem : ∀ φ b, (baseSurface h htwo).componentOf φ ∈ K → φ.endClass h b ∈ S :=
    fun φ b g => (Set.Finite.mem_toFinset _).2 ⟨(φ, b), g, rfl⟩
  have hcard : S.card ≤ 2 * K.ncard := by
    rw [← ncard_eq_toFinset_card, ← ncard_prod_bool]
    refine (ncard_le_ncard (t := (fun q : (baseSurface h htwo).Component × Bool =>
      (Quotient.out q.1 : RoomFlag x).endClass h q.2) '' (K ×ˢ univ)) ?_ (toFinite _)).trans
        (ncard_image_le (toFinite _))
    rintro _ ⟨⟨φ, b⟩, g, rfl⟩
    obtain ⟨b', hb'⟩ := RoomFlag.range_endClass_eq h htwo (φ := φ)
      (ψ := Quotient.out ((baseSurface h htwo).componentOf φ))
      (Quotient.out_eq ((baseSurface h htwo).componentOf φ)).symm ▸ mem_range_self b
    exact ⟨(_, b'), ⟨g, mem_univ _⟩, hb'⟩
  have h₁ := two_mul_ncard_cellsOn_one_le h htwo K S hmem
  have hfrom : ∀ C ∈ S, ∃ φ b, (baseSurface h htwo).componentOf φ ∈ K ∧ φ.endClass h b = C :=
    fun C g => by
      obtain ⟨⟨φ, b⟩, g', e⟩ := (Set.Finite.mem_toFinset _).1 g
      exact ⟨φ, b, g', e⟩
  have h₀ := sum_ncard_classFaces_le h htwo hl hlink 0 hK S hfrom
  have h₂ := sum_ncard_classFaces_le h htwo hl hlink 2 hK S hfrom
  have hsum : ∀ C : EndClass V x, (classFaces C 1).ncard ≤
      B₀ + (classFaces C 0).ncard + (classFaces C 2).ncard := fun C => by
    have hle : {D : endFaces V x 2 | Quotient.mk _ D = C}.ncard ≤ (classFaces C 2).ncard :=
      ncard_le_ncard_of_injOn Subtype.val (fun D g => ⟨D.2, D, g, subset_rfl⟩)
        Subtype.val_injective.injOn ((endFaces_finite (V := V) (x := x) 2).subset fun _ g => g.1)
    have := hD C
    omega
  have h₃ := Finset.sum_le_sum (s := S) fun C _ => hsum C
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h₃
  have h₄ : S.card * (B₀ + 2 ^ 26 * Fintype.card τ) ≤
      2 * K.ncard * (B₀ + 2 ^ 26 * Fintype.card τ) := Nat.mul_le_mul_right _ hcard
  have h₅ : 2 * ((baseSurface h htwo).cellsOn 1 K).ncard ≤
      2 * ((baseSurface h htwo).cellsOn 0 K).ncard + 2 * ((baseSurface h htwo).cellsOn 2 K).ncard +
        2 * K.ncard * (B₀ + 2 ^ 26 * Fintype.card τ) := by
    nlinarith
  rw [Bundle.FlagSurface.defectOn]
  push_cast [← Int.ofNat_le] at h₅ ⊢
  nlinarith

/-- **The defect of some components of the base**, by their number and the tetrahedra. -/
theorem defectOn_le (K : Set (baseSurface h htwo).Component) :
    (baseSurface h htwo).defectOn K ≤
      (K.ncard + 2 ^ 21 * Fintype.card τ ^ 2) * (B₀ + 2 ^ 26 * Fintype.card τ + 2) := by
  set A := {φ | ∃ k, (baseLabels hl h htwo).IsSpecial (chainList cells).2 k φ}
  set K' := K ∪ (baseSurface h htwo).componentOf '' A
  have hK' : K'.ncard ≤ K.ncard + 2 ^ 21 * Fintype.card τ ^ 2 :=
    (ncard_union_le _ _).trans (Nat.add_le_add_left
      ((ncard_image_le (toFinite _)).trans (ncard_special_le hl h htwo)) _)
  have h₁ := defectOn_le_of_special h htwo hl hlink hD (K := K') fun φ k g =>
    .inr ⟨φ, ⟨k, g⟩, rfl⟩
  have h₂ := Bundle.FlagSurface.defectOn_le_of_subset (B := baseSurface h htwo)
    (subset_union_left : K ⊆ K')
  have h₃ : (K' \ K).ncard ≤ K'.ncard := ncard_le_ncard sdiff_subset
  zify at hK' h₃
  nlinarith

/-- **The defect of the part over a saturated set of labels does not know the rest of the
base.** -/
theorem eulerDefect_part_le {U : Set ℕ} (hU : Bundle.IsSaturated (chainList cells).2 U) :
    ((isPartOf_baseLabels hl h htwo hlink).partSurface hU).eulerDefect ≤
      (Nat.card ((isPartOf_baseLabels hl h htwo hlink).partSurface hU).Component +
        2 ^ 21 * Fintype.card τ ^ 2) * (B₀ + 2 ^ 26 * Fintype.card τ + 2) := by
  rw [Bundle.FlagSurface.eulerDefect_restrict, Bundle.FlagSurface.card_component_restrict]
  exact defectOn_le h htwo hl hlink hD _

end LowDimensionalTopology.Tower
