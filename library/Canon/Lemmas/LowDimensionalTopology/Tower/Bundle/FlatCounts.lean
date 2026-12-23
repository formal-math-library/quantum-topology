/-
The base of the parallel cells is as small as the flat surface allows.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseForest
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatEnds

/-!
# Counts at the base

At most `2 ^ 7` cells to a tetrahedron are no rooms.  They hold the simplices with a label outside
the product and the special cells, and besides their faces the band ends are two copies of the
base.  So the defect and the components of the base are bounded by those of the flat surface and
the number of tetrahedra.

## Main results

* `LowDimensionalTopology.Tower.ncard_outside_le`, `LowDimensionalTopology.Tower.ncard_special_le`.
* `LowDimensionalTopology.Tower.two_mul_eulerDefect_le`, `LowDimensionalTopology.Tower.card_component_le`.
* `LowDimensionalTopology.Tower.component_eq_of_endClass_eq`: a class is over one component without special
  cells.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing

noncomputable section

namespace LowDimensionalTopology.Tower

namespace Bundle

namespace ProductLabels

variable {Φ : Type} {B : FlagSurface Φ} {n : ℕ} (L : ProductLabels B n)

/-- The labels over one cell agree up to an exchange of the ends. -/
theorem exists_lab_eq {k : Fin 3} {φ ψ : Φ} (hs : B.SameCell k φ ψ) :
    ∃ ε : Bool, ∀ l, L.lab φ k l = L.lab ψ k (flipLevel ε l) := by
  induction hs with
  | rel a b hab =>
    rcases hab with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · exact ⟨false, fun l => by rw [L.lab_sv a k hk]; cases l <;> simp [flipLevel]⟩
    · exact ⟨false, fun l => by rw [L.lab_se a k hk]; cases l <;> simp [flipLevel]⟩
    · refine ⟨L.twist a, fun l => ?_⟩
      rw [L.lab_sf a k hk]
      cases l <;> simp [flipLevel]
  | refl a => exact ⟨false, fun l => by cases l <;> simp [flipLevel]⟩
  | symm a b _ ih =>
    obtain ⟨ε, hε⟩ := ih
    exact ⟨ε, fun l => by rw [hε]; cases l <;> simp [flipLevel]⟩
  | trans a b c _ _ ih ih' =>
    obtain ⟨ε, hε⟩ := ih
    obtain ⟨ε', hε'⟩ := ih'
    refine ⟨xor ε ε', fun l => ?_⟩
    rw [hε, hε']
    cases l <;> cases ε <;> cases ε' <;> simp [flipLevel]

end ProductLabels

end Bundle

variable {τ : Type} [Fintype τ] {x : τ × Fin 10 → ℕ} {N : ℕ} {V : τ → Fin 4 → Fin N}
  {cells : List (List (List ℕ × List ℕ))} {point : List ℕ → Fin N → ℝ}
  {code : ∀ p : Σ t, Position x t, Fin 4 ⊕ PositionSide p.2 → ℕ}

/-- The faces of the cells that are no rooms. -/
def coreFaces (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) : Set (Finset (Fin N → ℝ)) :=
  {C | ∃ c : Σ t, Position x t, IsCore c.2 ∧
    IsFaceOf positionSides positionPoint (fun a : Σ t, Position x t => placeMap V a.1) c C}

/-- At most `2 ^ 7` cells to a tetrahedron are no rooms. -/
theorem card_core_le :
    Nat.card {c : Σ t, Position x t // IsCore c.2} ≤ 2 ^ 7 * Fintype.card τ := by
  refine (Nat.card_le_card_of_injective
    (β := Σ t, {p : Position x t // ∀ k, ¬IsBetween p k}) (fun c => ⟨c.1.1, c.1.2, c.2⟩)
    fun c c' he => Subtype.ext (congrArg (fun a => (⟨a.1, a.2.1⟩ : Σ t, Position x t)) he)).trans ?_
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum fun t _ => card_not_between_le (x := x) (t := t)).trans (le_of_eq ?_)
  simp [mul_comm]

/-- Their faces are boundedly many to a tetrahedron. -/
theorem ncard_coreFaces_le :
    (coreFaces V x).Finite ∧ (coreFaces V x).ncard ≤ 2 ^ 25 * Fintype.card τ := by
  classical
  let g : (Σ c : {c : Σ t, Position x t // IsCore c.2}, Finset (Fin 4 ⊕ PositionSide c.1.2)) →
      Finset (Fin N → ℝ) := fun a => Retriangulate.faceSet positionSides positionPoint
    (fun a : Σ t, Position x t => placeMap V a.1) a.1.1 a.2
  have hsub : coreFaces V x ⊆ range g := by
    rintro C ⟨c, hc, S, -, rfl⟩
    exact ⟨⟨⟨c, hc⟩, S⟩, rfl⟩
  refine ⟨(Set.finite_range g).subset hsub, (Set.ncard_le_ncard hsub (Set.finite_range g)).trans ?_⟩
  refine (Finite.card_range_le g).trans ?_
  refine (Nat.card_le_card_of_injective (β := {c : Σ t, Position x t // IsCore c.2} ×
      Finset (Fin 4 ⊕ Fin 7 × Bool))
    (fun a => (a.1, a.2.image (Sum.map id Subtype.val))) ?_).trans ?_
  · rintro ⟨c, S⟩ ⟨c', S'⟩ he
    obtain ⟨rfl, he⟩ := Prod.mk.inj he
    obtain rfl : S = S' := Finset.image_injective (Sum.map_injective.2 ⟨Function.injective_id,
      Subtype.val_injective⟩) he
    rfl
  · rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Finset _)]
    simp only [Fintype.card_finset, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have := card_core_le (x := x)
    omega

variable (hl : IsCellListing positionSides positionPoint
  (fun a : Σ t, Position x t => placeMap V a.1) cells point code)
  (h : IsLabelledNumbers V x) (htwo : IsTriangleAtMostTwo V)
include hl h htwo

omit [Fintype τ] in
/-- A simplex reaching outside is in a cell that is no room. -/
theorem exists_core_of_outside {m : List ℕ} (hm : m ∈ (chainList cells).2)
    (hout : ∃ j ∈ m, ∀ i ∈ (baseLabels hl h htwo).range, (i : ℕ) ≠ j) :
    ∃ c : Σ t, Position x t, IsCore c.2 ∧ ∀ j ∈ m, ∃ a : Fin ((chainList cells).1 + 1),
      (a : ℕ) = j ∧ IsFaceOf positionSides positionPoint
        (fun a : Σ t, Position x t => placeMap V a.1) c
          (IsCellListing.labelFace cells point a) := by
  obtain ⟨c, hfaces, -⟩ := exists_cell_of_member hl hm
  obtain ⟨j, hj, hno⟩ := hout
  refine ⟨c, by_contra fun g => ?_, hfaces⟩
  obtain ⟨a, rfl, ha⟩ := hfaces j hj
  obtain ⟨r, rfl⟩ := exists_room_of_not_isCore ha g
  exact hno a (mem_range_baseLabels_of_room hl h htwo r ha) rfl

/-- **The simplices with a label outside are boundedly many to a tetrahedron.** -/
theorem ncard_outside_le :
    {m | m ∈ (chainList cells).2 ∧
      ∃ j ∈ m, ∀ i ∈ (baseLabels hl h htwo).range, (i : ℕ) ≠ j}.ncard ≤
        2 ^ 79 * Fintype.card τ := by
  classical
  set A := {m | m ∈ (chainList cells).2 ∧
    ∃ j ∈ m, ∀ i ∈ (baseLabels hl h htwo).range, (i : ℕ) ≠ j}
  choose c hcore hfaces using fun m : A => exists_core_of_outside hl h htwo m.2.1 m.2.2
  have hlen : ∀ m : A, m.1.length = 4 := fun m => by
    obtain ⟨F, hF, hFm⟩ := List.mem_map.1 m.2.1
    obtain ⟨cell, -, d, -, π, -, rfl⟩ := mem_allFlags.1 hF
    simp [← hFm, flagFaces]
  choose a ha S hS hface using fun (m : A) (i : Fin 4) =>
    hfaces m (m.1[(i : ℕ)]'((hlen m).symm ▸ i.isLt)) (List.getElem_mem _)
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_injective (β := {c : Σ t, Position x t // IsCore c.2} ×
      (Fin 4 → Finset (Fin 4 ⊕ Fin 7 × Bool)))
    (fun m => (⟨c m, hcore m⟩, fun i => (S m i).image (Sum.map id Subtype.val))) ?_).trans ?_
  · intro m m' he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    have hc : c m = c m' := congrArg Subtype.val he₁
    refine Subtype.ext (List.ext_getElem ((hlen m).trans (hlen m').symm) fun i hi hi' => ?_)
    have hi₄ : i < 4 := hlen m ▸ hi
    refine (ha m ⟨i, hi₄⟩).symm.trans (Eq.trans ?_ (ha m' ⟨i, hi₄⟩))
    refine congrArg Fin.val (hl.labelFace_spec.1 ((hface m ⟨i, hi₄⟩).symm.trans
      (Eq.trans ?_ (hface m' ⟨i, hi₄⟩))))
    have hSS := congrFun he₂ ⟨i, hi₄⟩
    revert hSS
    generalize S m ⟨i, hi₄⟩ = S₁, S m' ⟨i, hi₄⟩ = S₂
    revert S₁
    rw [hc]
    intro S₁ hSS
    rw [Finset.image_injective (Sum.map_injective.2 ⟨Function.injective_id,
      Subtype.val_injective⟩) hSS]
  · rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 4 → _)]
    simp only [Fintype.card_fun, Fintype.card_finset, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    have := card_core_le (x := x)
    omega

/-- **The special flags are quadratically many.** -/
theorem ncard_special_le :
    {φ | ∃ k, (baseLabels hl h htwo).IsSpecial (chainList cells).2 k φ}.ncard ≤
      2 ^ 21 * Fintype.card τ ^ 2 := by
  classical
  set A := {φ | ∃ k, (baseLabels hl h htwo).IsSpecial (chainList cells).2 k φ}
  have hwit : ∀ φ : A, ∃ (c : {c : Σ t, Position x t // IsCore c.2})
      (j : CutCorner (positionCuts c.1.2)) (e : CrossingEdge φ.1.room.typ) (s : Bool),
      placeMap V c.1.1 (positionPoint c.1 j) = fibreEnd V φ.1.room.pos φ.1.room.typ (e, s) := by
    rintro ⟨φ, k, m, hm, hout, l, hlm⟩
    obtain ⟨c, hc, hfaces⟩ := exists_core_of_outside hl h htwo hm hout
    obtain ⟨a, ha, hCa⟩ := hfaces _ hlm
    obtain rfl : a = φ.label hl h k l := Fin.ext ha
    rw [φ.labelFace_label hl h] at hCa
    obtain ⟨S, -, hS⟩ := hCa
    obtain ⟨e, he⟩ := φ.corners_nonempty k
    obtain ⟨s, hs⟩ := levelEnds_nonempty l
    have := (RoomFlag.fibreEnd_mem_overFace_iff h φ (c := (e, s))).2 ⟨he, hs⟩
    rw [← hS] at this
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
    exact ⟨⟨c, hc⟩, j, e, s, hj⟩
  choose c j e s he using hwit
  let code' : ∀ c : Σ t, Position x t, CutCorner (positionCuts c.2) →
      Fin 4 ⊕ (Fin 7 × Bool) × Fin 4 × Fin 4 := fun _ =>
    Sum.map Subtype.val fun q => (q.1.1.1, q.1.2)
  have hcode : ∀ c, Function.Injective (code' c) := fun _ =>
    Sum.map_injective.2 ⟨Subtype.val_injective, fun q q' g => by
      obtain ⟨g₁, g₂⟩ := Prod.mk.inj g
      exact Subtype.ext (Prod.ext (Subtype.ext g₁) g₂)⟩
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_injective (β := {c : Σ t, Position x t // IsCore c.2} ×
      (Fin 4 ⊕ (Fin 7 × Bool) × Fin 4 × Fin 4) × τ × (Fin 4 × Fin 4) × Fin 4)
    (fun φ => (c φ, code' _ (j φ), φ.1.room.tet, φ.1.edge.1, φ.1.face)) ?_).trans ?_
  · intro φ ψ g
    simp only [Prod.mk.injEq] at g
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := g
    have hm := he φ
    have hm' := he ψ
    revert g₂ hm
    generalize j φ = j₁
    revert j₁
    rw [g₁]
    intro j₁ g₂ hm
    rw [hcode _ g₂, hm'] at hm
    have hr : ψ.1.room = φ.1.room := Room.eq_of_fibreMid_eq h g₃.symm
      (fibreMid_eq_of_fibreEnd_eq h φ.1.room.between hm.symm)
    obtain ⟨⟨r, d, a, p₁, p₂⟩, _⟩ := φ
    obtain ⟨⟨r', ⟨d', hd'⟩, a', q₁, q₂⟩, _⟩ := ψ
    obtain rfl : r' = r := hr
    obtain ⟨d, hd⟩ := d
    simp only at g₄ g₅
    subst g₄ g₅
    rfl
  · simp only [Nat.card_prod, Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Nat.card_fin,
      Fintype.card_bool, Nat.card_eq_fintype_card (α := τ)]
    have := card_core_le (x := x)
    calc _ ≤ (2 ^ 7 * Fintype.card τ) * ((4 + 7 * 2 * (4 * 4)) * (Fintype.card τ * (4 * 4 * 4))) :=
          Nat.mul_le_mul_right _ this
      _ ≤ _ := by nlinarith

omit [Fintype τ] hl in
/-- The ends over the edges of the base are two for each. -/
theorem edgeEnd_injective : Function.Injective fun a : (baseSurface h htwo).Cell 1 × Bool =>
    (Quotient.out a.1 : RoomFlag x).overFace V 1 (some a.2) := by
  rintro ⟨c, b⟩ ⟨c', b'⟩ he
  obtain ⟨hmid, -, -⟩ := RoomFlag.image_mid_eq_of_overFace_eq h he
  obtain rfl : c = c' := by
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    exact RoomFlag.cellOf_one_eq h htwo hmid
  obtain ⟨-, hb⟩ := (Quotient.out c : RoomFlag x).overFace_injective h he
  obtain rfl : b = b' := Option.some_injective _ hb
  rfl

/-- **The defect of the base is at most that of the surface and the number of tetrahedra.** -/
theorem two_mul_eulerDefect_le :
    2 * (baseSurface h htwo).eulerDefect ≤ flatDefect V x + 2 ^ 26 * Fintype.card τ := by
  classical
  have hsurj : ∀ k : Fin 3, (endFaces V x k).ncard ≤
      2 * Nat.card ((baseSurface h htwo).Cell k) + 2 ^ 25 * Fintype.card τ := by
    intro k
    let g : (baseSurface h htwo).Cell k × Bool → Finset (Fin N → ℝ) := fun a =>
      (Quotient.out a.1 : RoomFlag x).overFace V k (some a.2)
    have hsub : endFaces V x k ⊆ range g ∪ coreFaces V x := by
      intro C hC
      rcases exists_overFace_of_mem_endFaces h hC with hc | ⟨φ, b, rfl⟩
      · exact Or.inr hc
      refine Or.inl ?_
      set c := (baseSurface h htwo).cellOf k φ
      obtain ⟨ε, hε⟩ := (baseLabels hl h htwo).exists_lab_eq (k := k) (φ := φ)
        (ψ := Quotient.out c) ((baseSurface h htwo).cellOf_eq_iff.1 (Quotient.out_eq c).symm)
      exact ⟨(c, xor b ε), ((RoomFlag.label_eq_iff hl h).1
        ((hε (some b)).trans (by simp [Bundle.flipLevel, baseLabels, Bool.xor_comm]))).symm⟩
    refine (Set.ncard_le_ncard hsub ((Set.finite_range g).union ncard_coreFaces_le.1)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add ((Finite.card_range_le g).trans ?_)
        ncard_coreFaces_le.2))
    simp [Nat.card_prod, mul_comm]
  have hinj : 2 * Nat.card ((baseSurface h htwo).Cell 1) ≤ (endFaces V x 1).ncard := by
    have := (endFaces_finite (V := V) (x := x) 1).to_subtype
    rw [← Nat.card_coe_set_eq]
    refine le_trans (by simp [Nat.card_prod, mul_comm]) (Nat.card_le_card_of_injective
      (fun a : (baseSurface h htwo).Cell 1 × Bool =>
        (⟨_, overFace_mem_endFaces h (Quotient.out a.1) 1 a.2⟩ : endFaces V x 1)) ?_)
    exact fun _ _ he => edgeEnd_injective h htwo (congrArg Subtype.val he)
  have h₀ := hsurj 0
  have h₂ := hsurj 2
  simp only [Bundle.FlagSurface.eulerDefect, flatDefect, Nat.cast_add]
  have := Int.le_natAbs
    (a := ((endFaces V x 1).ncard : ℤ) - (endFaces V x 0).ncard - (endFaces V x 2).ncard)
  omega

omit [Fintype τ] hl in
/-- Neighbouring polygons on the band ends are over one component, unless a side is special. -/
theorem component_eq_of_adjacent {φ ψ : RoomFlag x} {b b' : Bool} {E : Finset (Fin N → ℝ)}
    (hE : E ∈ endFaces V x 1) (hφ : E ⊆ φ.overFace V 2 (some b))
    (hψ : E ⊆ ψ.overFace V 2 (some b')) :
    (Quotient.mk _ φ : (baseSurface h htwo).Component) = Quotient.mk _ ψ := by
  classical
  have key : ∀ {φ : RoomFlag x} {b : Bool}, E ⊆ φ.overFace V 2 (some b) →
      ∃ χ : RoomFlag x, χ.room = φ.room ∧ ∃ k l, E = χ.overFace V k l := by
    intro φ b hsub
    obtain ⟨S, -, hS⟩ := φ.isFaceOf_overFace h 2 (some b)
    obtain ⟨c, hc⟩ := hE.1
    exact exists_overFace_of_isFaceOf h φ.room (h.isCellFamily.isFaceOf_of_subset hc fun y hy =>
      (h.isCellFamily.mem_of_mem_faceSet (S := S) (hS.symm.subset (hsub hy))).2)
  have hkind : ∀ {χ : RoomFlag x} {k l}, E = χ.overFace V k l → k = 1 := fun {χ k l} g => by
    have := hE.2.2
    rw [g, card_faceSupport_overFace h] at this
    exact Fin.ext (by omega)
  obtain ⟨χ, hχ, k, l, e⟩ := key hφ
  obtain ⟨χ', hχ', k', l', e'⟩ := key hψ
  obtain rfl := hkind e
  obtain rfl := hkind e'
  have hsame : ∀ {k} {a a' : RoomFlag x}, (baseSurface h htwo).cellOf k a =
      (baseSurface h htwo).cellOf k a' →
        (Quotient.mk _ a : (baseSurface h htwo).Component) = Quotient.mk _ a' :=
    fun g => Bundle.FlagSurface.componentOf_eq g
  exact ((hsame (RoomFlag.cellOf_two_eq h htwo hχ.symm)).trans
    (hsame (RoomFlag.cellOf_one_eq h htwo
      (RoomFlag.image_mid_eq_of_overFace_eq h (e.symm.trans e')).1))).trans
    (hsame (RoomFlag.cellOf_two_eq h htwo hχ'))

omit [Fintype τ] in
/-- **A class of polygons on the band ends is over one component without special cells.** -/
theorem component_eq_of_endClass_eq (hlink : IsEdgeLinked V) {φ ψ : RoomFlag x} {b b' : Bool}
    (hns : (Quotient.mk _ φ : (baseSurface h htwo).Component) ∉ Quotient.mk _ ''
      {χ | ∃ k, (baseLabels hl h htwo).IsSpecial (chainList cells).2 k χ})
    (he : (Quotient.mk _ ⟨_, overFace_mem_endFaces h φ 2 b⟩ : EndClass V x) =
      Quotient.mk _ ⟨_, overFace_mem_endFaces h ψ 2 b'⟩) :
    (Quotient.mk _ φ : (baseSurface h htwo).Component) = Quotient.mk _ ψ := by
  classical
  set B := baseSurface h htwo
  set A := {χ | ∃ k, (baseLabels hl h htwo).IsSpecial (chainList cells).2 k χ}
  let K : RoomFlag x → B.Component := Quotient.mk _
  -- a class of polygons carries one component without special flags
  let P : endFaces V x 2 → B.Component → Prop := fun C K₀ =>
    ∃ φ b, C.1 = φ.overFace V 2 (some b) ∧ K φ = K₀
  have hstep : ∀ {C D : endFaces V x 2} {K₀}, K₀ ∉ K '' A →
      (∃ E ∈ endFaces V x 1, E ⊆ C.1 ∧ E ⊆ D.1) → P C K₀ → P D K₀ := by
    rintro C D K₀ hK₀ ⟨E, hE, hEC, hED⟩ ⟨φ, b, e, rfl⟩
    rcases exists_overFace_of_mem_endFaces h D.2 with ⟨c, hc, hcf⟩ | ⟨ψ, b', e'⟩
    · exfalso
      obtain ⟨⟨d, hd⟩, -, hcard⟩ := hE
      obtain ⟨S, -, hS⟩ := φ.isFaceOf_overFace h 2 (some b)
      obtain ⟨χ, hχ, k, l, g⟩ := exists_overFace_of_isFaceOf h φ.room
        (h.isCellFamily.isFaceOf_of_subset hd fun y hy =>
          (h.isCellFamily.mem_of_mem_faceSet (S := S) (hS.symm.subset (e ▸ hEC hy))).2)
      obtain ⟨S', -, hS'⟩ := hcf
      refine hK₀ ⟨χ, ⟨k, isSpecial_of_core hl h htwo χ k l (w := c.1) (q := c.2) hc fun y hy =>
        (h.isCellFamily.mem_of_mem_faceSet (S := S') (hS'.symm.subset (hED (g ▸ hy)))).2⟩, ?_⟩
      exact Bundle.FlagSurface.componentOf_eq (B := B) (RoomFlag.cellOf_two_eq h htwo hχ)
    · exact ⟨ψ, b', e', (component_eq_of_adjacent h htwo hE (e ▸ hEC) (e' ▸ hED)).symm⟩
  have hclass : ∀ {C D : endFaces V x 2} {K₀}, K₀ ∉ K '' A → Relation.EqvGen
      (fun C D : endFaces V x 2 => ∃ E ∈ endFaces V x 1, E ⊆ C.1 ∧ E ⊆ D.1) C D →
        (P C K₀ ↔ P D K₀) := by
    intro C D K₀ hK₀ hCD
    induction hCD with
    | rel a b hab =>
      exact ⟨hstep hK₀ hab, hstep hK₀ (hab.imp fun E g => ⟨g.1, g.2.2, g.2.1⟩)⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  obtain ⟨χ, c, g, hχ⟩ := (hclass hns (Quotient.exact he)).1 ⟨φ, b, rfl, rfl⟩
  rw [← hχ]
  rcases (isPartOf_baseLabels hl h htwo hlink).cell_eq ψ χ 2 (some b') (some c)
    ((RoomFlag.label_eq_iff hl h).2 g) with g' | ⟨-, g'⟩
  · exact (Bundle.FlagSurface.componentOf_eq (B := B) g').symm
  · exact absurd rfl ((isPartOf_baseLabels hl h htwo hlink).special_ne χ 2 g')

/-- **The components of the base are at most those of the surface and the special flags.** -/
theorem card_component_le (hlink : IsEdgeLinked V) :
    Nat.card (baseSurface h htwo).Component ≤
      Nat.card (EndClass V x) + 2 ^ 21 * Fintype.card τ ^ 2 := by
  set B := baseSurface h htwo
  set A := {φ | ∃ k, (baseLabels hl h htwo).IsSpecial (chainList cells).2 k φ}
  let K : RoomFlag x → B.Component := Quotient.mk _
  let f : B.Component → EndClass V x := fun K₀ =>
    Quotient.mk _ ⟨_, overFace_mem_endFaces h (Quotient.out K₀) 2 false⟩
  have hinj : InjOn f (K '' A)ᶜ := by
    intro K₁ hK₁ K₂ _ he
    rw [← Quotient.out_eq K₁, ← Quotient.out_eq K₂]
    exact component_eq_of_endClass_eq hl h htwo hlink
      (by rwa [Quotient.out_eq K₁]) he
  rw [← Set.ncard_add_ncard_compl (K '' A), add_comm]
  refine Nat.add_le_add ?_ ((Set.ncard_image_le (Set.toFinite A)).trans
    (ncard_special_le hl h htwo))
  rw [← Set.ncard_univ]
  exact Set.ncard_le_ncard_of_injOn f (fun _ _ => mem_univ _) hinj

end LowDimensionalTopology.Tower
