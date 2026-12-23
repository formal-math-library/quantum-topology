import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CircleHomology
import Canon.Other.Proofs.Manifold.Torsion.CellularComplex
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The circle as an example for Turaev torsion

The circle with one cell in each of the degrees `0` and `1`, its covering by the line as maximal
abelian covering, lifts of the two cells, and the based cellular chain complex, whose only
differential is `u - 1` for the class `u` of the loop once round.
-/

noncomputable section

namespace Canon.TorsionExample

open Topology Metric Set

/-- The circle `ℝ/ℤ`. -/
abbrev Circ : Type := AddCircle (1 : ℝ)

/-- One cell in each of the degrees `0` and `1`. -/
def Cells : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => Empty

theorem norm_fin_one (v : Fin 1 → ℝ) : ‖v‖ = |v 0| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => by fin_cases i; rfl)
    (norm_le_pi_norm v 0)

/-- The point `0`, as a cell of dimension zero. -/
def pointMap : PartialEquiv (Fin 0 → ℝ) Circ where
  toFun _ := 0
  invFun _ := 0
  source := ball 0 1
  target := {0}
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_self one_pos
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ hz := (mem_singleton_iff.mp hz).symm

/-- The rest of the circle, as a cell of dimension one: the interval `[-1, 1]` run once round. -/
def edgeMap : PartialEquiv (Fin 1 → ℝ) Circ where
  toFun v := ((v 0 + 1) / 2 : ℝ)
  invFun z := fun _ => 2 * (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) - 1
  source := ball 0 1
  target := {0}ᶜ
  map_source' v hv := by
    rw [mem_ball_zero_iff, norm_fin_one, abs_lt] at hv
    intro h
    have h' := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
      (a := (v 0 + 1) / 2) ⟨by linarith, by linarith⟩).mp h
    linarith
  map_target' z hz := by
    have hI := (AddCircle.equivIco (1 : ℝ) 0 z).2
    have hne : (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) ≠ 0 := fun h => hz (by
      rw [mem_singleton_iff, ← AddCircle.coe_equivIco (a := (0 : ℝ)) (y := z), h]
      rfl)
    rw [mem_ball_zero_iff, norm_fin_one, abs_lt]
    have := hI.1.lt_of_ne' hne
    constructor <;> linarith [hI.2]
  left_inv' v hv := by
    rw [mem_ball_zero_iff, norm_fin_one, abs_lt] at hv
    funext i
    rw [AddCircle.equivIco_coe_of_mem (by constructor <;> linarith)]
    fin_cases i
    dsimp
    ring
  right_inv' z _ := by
    rw [show (2 * (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) - 1 + 1) / 2
      = (AddCircle.equivIco (1 : ℝ) 0 z : ℝ) by ring]
    exact AddCircle.coe_equivIco

/-- The characteristic maps. -/
def charMap : ∀ n, Cells n → PartialEquiv (Fin n → ℝ) Circ
  | 0, _ => pointMap
  | 1, _ => edgeMap
  | _ + 2, i => i.elim

theorem continuous_edgeMap : Continuous edgeMap :=
  continuous_quotient_mk'.comp (((continuous_apply 0).add continuous_const).div_const 2)

theorem eventually_isEmpty : ∀ᶠ n in Filter.atTop, IsEmpty (Cells n) :=
  Filter.eventually_atTop.mpr ⟨2, fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact inferInstanceAs (IsEmpty Empty)⟩

theorem finite_cells : ∀ n, _root_.Finite (Cells n)
  | 0 => inferInstanceAs (_root_.Finite Unit)
  | 1 => inferInstanceAs (_root_.Finite Unit)
  | _ + 2 => inferInstanceAs (_root_.Finite Empty)

theorem charMap_source : ∀ n i, (charMap n i).source = ball 0 1
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, i => i.elim

theorem charMap_continuousOn : ∀ n i, ContinuousOn (charMap n i) (closedBall 0 1)
  | 0, _ => continuousOn_const
  | 1, _ => continuous_edgeMap.continuousOn
  | _ + 2, i => i.elim

theorem charMap_continuousOn_symm : ∀ n i, ContinuousOn (charMap n i).symm (charMap n i).target
  | 0, _ => continuousOn_const
  | 1, _ => continuousOn_pi.mpr fun _ z hz => by
      have h : ContinuousAt (fun z => (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) z :=
        continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 hz)
      exact ((h.const_mul 2).sub continuousAt_const).continuousWithinAt
  | _ + 2, i => i.elim

theorem pairwiseDisjoint :
    (univ : Set (Σ n, Cells n)).PairwiseDisjoint (fun a => charMap a.1 a.2 '' ball 0 1) := by
  have key : ∀ v : Fin 1 → ℝ, v ∈ ball (0 : Fin 1 → ℝ) 1 → edgeMap v ≠ 0 := fun v hv =>
    edgeMap.map_source hv
  rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
  rcases n with _ | _ | n
  · rcases m with _ | _ | m
    · exact absurd rfl hne
    · refine Set.disjoint_left.mpr ?_
      rintro _ ⟨v, -, rfl⟩ ⟨w, hw, h⟩
      exact key w hw h
    · exact j.elim
  · rcases m with _ | _ | m
    · refine Set.disjoint_left.mpr ?_
      rintro _ ⟨v, hv, rfl⟩ ⟨w, -, h⟩
      exact key v hv h.symm
    · exact absurd rfl hne
    · exact j.elim
  · exact i.elim

theorem mapsTo : ∀ n (i : Cells n), MapsTo (charMap n i) (sphere 0 1)
    (⋃ (m < n) (j : Cells m), charMap m j '' closedBall 0 1)
  | 0, _ => fun v hv => by
      rw [mem_sphere_zero_iff_norm, Subsingleton.elim v 0, norm_zero] at hv
      exact absurd hv zero_ne_one
  | 1, _ => fun v hv => by
      rw [mem_sphere_zero_iff_norm, norm_fin_one] at hv
      refine mem_iUnion₂.mpr ⟨0, Nat.one_pos, mem_iUnion.mpr
        ⟨(), 0, mem_closedBall_self zero_le_one, ?_⟩⟩
      change (0 : Circ) = (((v 0 + 1) / 2 : ℝ) : Circ)
      rcases (abs_eq zero_le_one).mp hv with h | h <;> rw [h]
      · rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num]
        exact (AddCircle.coe_period 1).symm
      · rw [show ((-1 : ℝ) + 1) / 2 = 0 by norm_num]
        rfl
  | _ + 2, i => i.elim

theorem union_cells : ⋃ (n : ℕ) (j : Cells n), charMap n j '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun z => ?_
  by_cases hz : z = 0
  · exact mem_iUnion₂.mpr ⟨0, (), 0, mem_closedBall_self zero_le_one, hz.symm⟩
  · exact mem_iUnion₂.mpr ⟨1, (), edgeMap.symm z,
      ball_subset_closedBall (edgeMap.map_target hz), edgeMap.right_inv hz⟩

/-- The CW structure of the circle with two cells. -/
@[instance_reducible]
def cwComplex : CWComplex (univ : Set Circ) :=
  CWComplex.mkFinite univ Cells charMap eventually_isEmpty finite_cells charMap_source
    charMap_continuousOn charMap_continuousOn_symm pairwiseDisjoint mapsTo union_cells

attribute [local instance] cwComplex

theorem finite_cwComplex : RelCWComplex.Finite (univ : Set Circ) :=
  CWComplex.finite_mkFinite univ Cells charMap eventually_isEmpty finite_cells charMap_source
    charMap_continuousOn charMap_continuousOn_symm pairwiseDisjoint mapsTo union_cells

attribute [local instance] finite_cwComplex

/-- The cell of dimension zero. -/
def vertexCell : Cell Circ 0 := ()

/-- The cell of dimension one. -/
def edgeCell : Cell Circ 1 := ()

theorem subsingleton_cell : ∀ n, Subsingleton (Cell Circ n)
  | 0 => inferInstanceAs (Subsingleton Unit)
  | 1 => inferInstanceAs (Subsingleton Unit)
  | _ + 2 => inferInstanceAs (Subsingleton Empty)

theorem cellMap_edge (v : closedBall (0 : Fin 1 → ℝ) 1) :
    cellMap 1 edgeCell v = (((v : Fin 1 → ℝ) 0 + 1) / 2 : ℝ) := rfl

theorem cellMap_vertex (v : closedBall (0 : Fin 0 → ℝ) 1) : cellMap 0 vertexCell v = 0 := rfl

/-! ### The covering by the line -/

/-- The first homology of the circle, written multiplicatively. -/
abbrev HOne : Type := Abelianization (FundamentalGroup Circ 0)

/-- The lift `0` of the base point. -/
def origin : ((↑) : ℝ → Circ) ⁻¹' {(0 : Circ)} := ⟨0, AddCircle.coe_zero (p := (1 : ℝ))⟩

/-- The monodromy homomorphism to the group of integer translations. -/
def translation : FundamentalGroup Circ 0 →* Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) where
  toFun γ := ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupToMulOpposite
    origin γ).unop
  map_one' := by rw [map_one]; rfl
  map_mul' γ γ' := by rw [map_mul, MulOpposite.unop_mul, mul_comm]

theorem translation_bijective : Function.Bijective translation := by
  have := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupEquiv (e := origin)
  exact MulOpposite.unop_bijective.comp
    ⟨(AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupToMulOpposite_injective
      origin,
    (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupToMulOpposite_surjective
      origin⟩

/-- The deck translation of a homology class. -/
def deck : HOne →* Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) :=
  Abelianization.lift translation

theorem deck_of (γ : FundamentalGroup Circ 0) : deck (Abelianization.of γ) = translation γ :=
  Abelianization.lift_apply_of _ _

theorem deck_bijective : Function.Bijective deck := by
  refine ⟨fun a b h => ?_, fun g => ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact congrArg _ (translation_bijective.injective
      ((deck_of a).symm.trans (h.trans (deck_of b))))
  · obtain ⟨γ, rfl⟩ := translation_bijective.surjective g
    exact ⟨_, deck_of γ⟩

/-- The amount of a translation by an integer, as a real number. -/
def amount (g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) : ℝ :=
  Subtype.val (Multiplicative.toAdd g)

theorem amount_one : amount 1 = 0 := rfl

theorem amount_mul (g g' : Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) :
    amount (g * g') = amount g + amount g' := rfl

/-- Deck transformations of the line: translations by the class. -/
@[instance_reducible]
def deckAction : MulAction HOne ℝ where
  smul h r := amount (deck h) + r
  one_smul r := by
    change amount (deck 1) + r = r
    rw [map_one, amount_one, zero_add]
  mul_smul h h' r := by
    change amount (deck (h * h'))  + r
      = amount (deck h) + (amount (deck h') + r)
    rw [map_mul, amount_mul, add_assoc]

attribute [local instance] deckAction

theorem smul_def (h : HOne) (r : ℝ) :
    h • r = amount (deck h) + r := rfl

theorem isQuotientCoveringMap_coe : IsQuotientCoveringMap ((↑) : ℝ → Circ) HOne where
  __ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap
  continuous_const_smul h := continuous_const.add continuous_id
  apply_eq_iff_mem_orbit {a b} := by
    rw [(AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨h, hh⟩ := deck_bijective.surjective (Multiplicative.ofAdd g)
      exact ⟨h, by change amount (deck h) + b = g +ᵥ b; rw [hh]; rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨Multiplicative.toAdd (deck h), rfl⟩
  disjoint r := by
    obtain ⟨U, hU, hd⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).disjoint r
    refine ⟨U, hU, fun h hh => deck_bijective.injective ?_⟩
    rw [map_one]
    exact Multiplicative.toAdd.injective (hd _ hh)

/-- The covering of the circle by the line, as its maximal abelian covering. -/
def cover : MaximalAbelianCover Circ 0 where
  Total := ℝ
  topology := inferInstance
  action := deckAction
  proj := ((↑) : ℝ → Circ)
  isQuotientCoveringMap := isQuotientCoveringMap_coe
  pathConnected := inferInstance
  monodromy_eq γ e := by
    have hq := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
    obtain ⟨g, hg⟩ := hq.toMultiplicative.exists_toPermFiber_eq origin e
    have h0 := hq.unop_fundamentalGroupToMulOpposite_smul (γ := γ) (e := origin)
    have h1 := congrArg Subtype.val (hq.monodromy_toPermFiber (γ := γ) (e := origin)
      (g := Multiplicative.toAdd g))
    subst hg
    refine h1.trans ?_
    change amount g + ((hq.isCoveringMap.monodromy γ origin : _) : ℝ)
      = amount (deck (Abelianization.of γ)) + (amount g + (0 : ℝ))
    rw [deck_of, ← h0]
    change amount g + (amount (translation γ) + (0 : ℝ))
      = amount (translation γ) + (amount g + (0 : ℝ))
    abel

/-- The class of the loop once round. -/
def loopOne : FundamentalGroup Circ 0 :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (⟨⟨fun t => ((t : ℝ) : Circ), continuous_quotient_mk'.comp continuous_subtype_val⟩,
      AddCircle.coe_zero (p := (1 : ℝ)), AddCircle.coe_period (1 : ℝ)⟩ : Path (0 : Circ) 0))

/-- Its class in the first homology. -/
def generator : HOne := Abelianization.of loopOne

theorem translation_loopOne :
    amount (translation loopOne) = 1 := by
  have hq := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
  have h := hq.unop_fundamentalGroupToMulOpposite_smul (γ := loopOne) (e := origin)
  have h1 : (hq.isCoveringMap.monodromy loopOne origin : ℝ) = 1 := by
    refine congrArg Subtype.val (hq.isCoveringMap.monodromy_eq_of_map_eq (ey := ⟨1,
      AddCircle.coe_period (1 : ℝ)⟩) (Path.Homotopic.Quotient.mk
        (⟨⟨fun t => (t : ℝ), continuous_subtype_val⟩, rfl, rfl⟩ : Path (0 : ℝ) 1)) ?_)
    rfl
  change amount (translation loopOne) + 0
    = (hq.isCoveringMap.monodromy loopOne origin : ℝ) at h
  rw [add_zero] at h
  exact h.trans h1

theorem generator_smul (r : ℝ) : generator • r = 1 + r := by
  rw [smul_def, generator, deck_of, translation_loopOne]

theorem exists_zpow_eq (h : HOne) : ∃ m : ℤ, generator ^ m = h := by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (Multiplicative.toAdd (deck h)).2
  refine ⟨m, deck_bijective.injective ?_⟩
  apply Multiplicative.toAdd.injective
  ext
  rw [map_zpow, toAdd_zpow, AddSubgroup.coe_zsmul]
  change m • amount (deck generator) = amount (deck h)
  rw [show amount (deck generator) = 1 by
    rw [generator, deck_of]; exact translation_loopOne]
  exact hm

end Canon.TorsionExample

end
