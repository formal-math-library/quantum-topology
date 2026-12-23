/-
The flags of the middle polygons of the parallel cells make a cellular surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseFlags
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.MiddlePolygons

/-!
# The base of the parallel cells

A flag of a middle polygon is a corner with one of its two sides, the side given by the face of
the tetrahedron that it lies in.  Where a triangle is in two tetrahedra at most, the flag across a
side is unique, and the flags make a cellular surface whose vertices are not pinched.

## Main definitions and results

* `LowDimensionalTopology.Tower.Room`, `LowDimensionalTopology.Tower.RoomFlag`: the cells and the flags.
* `LowDimensionalTopology.Tower.IsTriangleAtMostTwo`, `LowDimensionalTopology.Tower.IsEdgeLinked`: the hypotheses on
  the complex.
* `LowDimensionalTopology.Tower.baseSurface`: the cellular surface.
* `LowDimensionalTopology.Tower.card_roomFlag_le`: it has at most `64` flags to a disc.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {x : τ × Fin 10 → ℕ} {N : ℕ} {V : τ → Fin 4 → Fin N}

/-- A cell between two discs of one type. -/
structure Room (x : τ × Fin 10 → ℕ) where
  /-- The tetrahedron. -/
  tet : τ
  /-- The position. -/
  pos : Position x tet
  /-- The type of the two discs. -/
  typ : Fin 7
  between : IsBetween pos typ
  nonempty : (cutBody (positionCuts pos)).Nonempty

/-- A room is known from its position. -/
theorem Room.ext' (hx : IsDiscNumbers x) {r r' : Room x}
    (he : (⟨r.tet, r.pos⟩ : Σ t, Position x t) = ⟨r'.tet, r'.pos⟩) : r = r' := by
  obtain ⟨t, p, k, hk, hne⟩ := r
  obtain ⟨t', p', k', hk', hne'⟩ := r'
  obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
  obtain rfl := eq_of_heq he
  obtain rfl := hk.unique hx hk' hne
  rfl

instance [Finite τ] : Finite (Room x) :=
  Finite.of_injective (fun r => ((⟨r.tet, r.pos⟩ : Σ t, Position x t), r.typ)) fun r r' he => by
    obtain ⟨t, p, k, hk, hne⟩ := r
    obtain ⟨t', p', k', hk', hne'⟩ := r'
    obtain ⟨he, rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    obtain rfl := eq_of_heq he
    rfl

/-- A corner of a middle polygon and a side at it, given by the face of the tetrahedron it is
in. -/
structure RoomFlag (x : τ × Fin 10 → ℕ) where
  /-- The cell. -/
  room : Room x
  /-- The edge of the tetrahedron at the corner. -/
  edge : CrossingEdge room.typ
  /-- The corner across the face of the side. -/
  face : Fin 4
  ne_left : face ≠ edge.1.1
  ne_right : face ≠ edge.1.2

instance [Finite τ] : Finite (RoomFlag x) :=
  Finite.of_injective (fun φ => (⟨φ.room, (φ.edge, φ.face)⟩ : Σ r : Room x,
    CrossingEdge r.typ × Fin 4)) fun φ ψ he => by
    obtain ⟨r, e, a, h₁, h₂⟩ := φ
    obtain ⟨r', e', a', h₁', h₂'⟩ := ψ
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq he)
    rfl

/-- Some edge across avoids the corner with another. -/
private theorem exists_avoiding_ne : ∀ (k : Fin 7) (e : Fin 4 × Fin 4) (a : Fin 4),
    e.1 ∈ separatedCorners k → e.2 ∉ separatedCorners k → a ≠ e.1 → a ≠ e.2 →
      ∃ q : Fin 4 × Fin 4, q.1 ∈ separatedCorners k ∧ q.2 ∉ separatedCorners k ∧ q ≠ e ∧
        a ≠ q.1 ∧ a ≠ q.2 := by
  decide +kernel

/-- Two edges across in a face cover it. -/
private theorem covers_of_avoiding : ∀ (k : Fin 7) (e q : CrossingEdge k) (a c : Fin 4),
    a ≠ e.1.1 → a ≠ e.1.2 → a ≠ q.1.1 → a ≠ q.1.2 → q ≠ e →
      c = a ∨ c = e.1.1 ∨ c = e.1.2 ∨ c = q.1.1 ∨ c = q.1.2 := by
  decide +kernel

/-- A face holds at most two edges across. -/
private theorem card_avoiding_le : ∀ (k : Fin 7) (a : Fin 4),
    ((Finset.univ : Finset (CrossingEdge k)).filter fun e => a ≠ e.1.1 ∧ a ≠ e.1.2).card ≤ 2 := by
  decide +kernel

/-- A side of a middle polygon has a second corner. -/
theorem exists_otherEdge (k : Fin 7) (e : CrossingEdge k) (a : Fin 4) (h₁ : a ≠ e.1.1)
    (h₂ : a ≠ e.1.2) : ∃ e', e' ≠ e ∧ (a ≠ e'.1.1 ∧ a ≠ e'.1.2) ∧
      (∀ c, c = a ∨ c = e.1.1 ∨ c = e.1.2 ∨ c = e'.1.1 ∨ c = e'.1.2) ∧
      ∀ e'' : CrossingEdge k, a ≠ e''.1.1 → a ≠ e''.1.2 → e'' = e ∨ e'' = e' := by
  obtain ⟨q, hq₁, hq₂, hqe, hq⟩ := exists_avoiding_ne k e.1 a e.2.1 e.2.2 h₁ h₂
  refine ⟨⟨q, hq₁, hq₂⟩, fun g => hqe (congrArg Subtype.val g), hq,
    fun c => covers_of_avoiding k e ⟨q, hq₁, hq₂⟩ a c h₁ h₂ hq.1 hq.2
      fun g => hqe (congrArg Subtype.val g), fun r hr₁ hr₂ => ?_⟩
  by_contra g
  rw [not_or] at g
  have h₃ : ({e, ⟨q, hq₁, hq₂⟩, r} : Finset (CrossingEdge k)).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, fun g' => hqe (congrArg Subtype.val g').symm, Ne.symm g.1,
      Ne.symm g.2, rfl⟩
  have h₄ := Finset.card_le_card (show ({e, ⟨q, hq₁, hq₂⟩, r} : Finset (CrossingEdge k)) ⊆
    Finset.univ.filter fun d => a ≠ d.1.1 ∧ a ≠ d.1.2 from fun d hd => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hd with rfl | rfl | rfl
      exacts [⟨h₁, h₂⟩, hq, ⟨hr₁, hr₂⟩])
  have := card_avoiding_le k a
  omega

/-- A corner of a middle polygon is on two sides. -/
theorem exists_otherFace : ∀ (k : Fin 7) (e : CrossingEdge k) (a : Fin 4), a ≠ e.1.1 → a ≠ e.1.2 →
    ∃ a', a' ≠ a ∧ (a' ≠ e.1.1 ∧ a' ≠ e.1.2) ∧
      ∀ a'', a'' ≠ e.1.1 → a'' ≠ e.1.2 → a'' = a ∨ a'' = a' := by
  decide

namespace RoomFlag

variable (φ ψ : RoomFlag x)

/-- The other corner of the side. -/
def otherEdge : CrossingEdge φ.room.typ :=
  (exists_otherEdge φ.room.typ φ.edge φ.face φ.ne_left φ.ne_right).choose

/-- The other side at the corner. -/
def otherFace : Fin 4 :=
  (exists_otherFace φ.room.typ φ.edge φ.face φ.ne_left φ.ne_right).choose

theorem otherEdge_spec : φ.otherEdge ≠ φ.edge ∧
    (φ.face ≠ φ.otherEdge.1.1 ∧ φ.face ≠ φ.otherEdge.1.2) ∧
    (∀ c, c = φ.face ∨ c = φ.edge.1.1 ∨ c = φ.edge.1.2 ∨ c = φ.otherEdge.1.1 ∨
      c = φ.otherEdge.1.2) ∧
    ∀ e : CrossingEdge φ.room.typ, φ.face ≠ e.1.1 → φ.face ≠ e.1.2 →
      e = φ.edge ∨ e = φ.otherEdge :=
  (exists_otherEdge φ.room.typ φ.edge φ.face φ.ne_left φ.ne_right).choose_spec

theorem otherFace_spec : φ.otherFace ≠ φ.face ∧
    (φ.otherFace ≠ φ.edge.1.1 ∧ φ.otherFace ≠ φ.edge.1.2) ∧
    ∀ a, a ≠ φ.edge.1.1 → a ≠ φ.edge.1.2 → a = φ.face ∨ a = φ.otherFace :=
  (exists_otherFace φ.room.typ φ.edge φ.face φ.ne_left φ.ne_right).choose_spec

/-- The flag at the other corner of the side. -/
def changeVertex : RoomFlag x :=
  ⟨φ.room, φ.otherEdge, φ.face, φ.otherEdge_spec.2.1.1, φ.otherEdge_spec.2.1.2⟩

/-- The flag on the other side at the corner. -/
def changeEdge : RoomFlag x :=
  ⟨φ.room, φ.edge, φ.otherFace, φ.otherFace_spec.2.1.1, φ.otherFace_spec.2.1.2⟩

theorem changeVertex_changeVertex : φ.changeVertex.changeVertex = φ := by
  obtain ⟨hne, hav, -, honly⟩ := φ.otherEdge_spec
  have e : φ.changeVertex.otherEdge = φ.edge :=
    ((honly _ φ.changeVertex.otherEdge_spec.2.1.1 φ.changeVertex.otherEdge_spec.2.1.2).resolve_right
      φ.changeVertex.otherEdge_spec.1)
  unfold changeVertex at e ⊢
  simp only [e]

theorem changeEdge_changeEdge : φ.changeEdge.changeEdge = φ := by
  obtain ⟨hne, hav, honly⟩ := φ.otherFace_spec
  have e : φ.changeEdge.otherFace = φ.face :=
    ((honly _ φ.changeEdge.otherFace_spec.2.1.1 φ.changeEdge.otherFace_spec.2.1.2).resolve_right
      φ.changeEdge.otherFace_spec.1)
  unfold changeEdge at e ⊢
  simp only [e]

theorem changeVertex_ne : φ.changeVertex ≠ φ := fun e => by
  obtain ⟨r, d, a, h₁, h₂⟩ := φ
  simp only [changeVertex, RoomFlag.mk.injEq, true_and, heq_eq_eq, and_true] at e
  exact (RoomFlag.otherEdge_spec ⟨r, d, a, h₁, h₂⟩).1 e

theorem changeEdge_ne : φ.changeEdge ≠ φ := fun e => φ.otherFace_spec.1 (congrArg face e)

/-- The corner of the middle polygon. -/
def mid (V : τ → Fin 4 → Fin N) : Fin N → ℝ :=
  fibreMid V φ.room.pos φ.room.typ φ.edge

/-- The other corner on the side. -/
def otherMid (V : τ → Fin 4 → Fin N) : Fin N → ℝ :=
  φ.changeVertex.mid V

theorem otherMid_changeVertex : φ.changeVertex.otherMid V = φ.mid V := by
  rw [otherMid, changeVertex_changeVertex]

/-- The two flags have one side, in two tetrahedra. -/
def IsAcross (V : τ → Fin 4 → Fin N) : Prop :=
  ψ.room.tet ≠ φ.room.tet ∧ ψ.mid V = φ.mid V ∧ ψ.otherMid V = φ.otherMid V

theorem IsAcross.symm {φ ψ : RoomFlag x} (h : φ.IsAcross ψ V) : ψ.IsAcross φ V :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem IsAcross.changeVertex {φ ψ : RoomFlag x} (h : φ.IsAcross ψ V) :
    φ.changeVertex.IsAcross ψ.changeVertex V :=
  ⟨h.1, h.2.2, by rw [otherMid_changeVertex, otherMid_changeVertex]; exact h.2.1⟩

end RoomFlag

/-- A triangle lies in two tetrahedra at most. -/
def IsTriangleAtMostTwo (V : τ → Fin 4 → Fin N) : Prop :=
  ∀ t u u' a, u ≠ t → u' ≠ t → (∀ b, b ≠ a → V t b ∈ range (V u)) →
    (∀ b, b ≠ a → V t b ∈ range (V u')) → u = u'

/-- The tetrahedra at an edge are joined through triangles at it. -/
def IsEdgeLinked (V : τ → Fin 4 → Fin N) : Prop :=
  ∀ t u b c b' c', b ≠ c → V t b = V u b' → V t c = V u c' →
    Relation.ReflTransGen (fun w w' => ∃ a i j, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧ V w i = V t b ∧
      V w j = V t c ∧ w ≠ w' ∧ ∀ d, d ≠ a → V w d ∈ range (V w')) t u

variable (h : IsLabelledNumbers V x)
include h

/-- A corner of a middle polygon in a tetrahedron is in one room of it. -/
theorem Room.eq_of_fibreMid_eq {r r' : Room x} (ht : r'.tet = r.tet) {e : CrossingEdge r.typ}
    {e' : CrossingEdge r'.typ}
    (hm : fibreMid V r.pos r.typ e = fibreMid V r'.pos r'.typ e') : r' = r := by
  obtain ⟨t, p, k, hk, hne⟩ := r
  obtain ⟨t', q, l, hl, hne'⟩ := r'
  obtain rfl : t' = t := ht
  change fibreMid V p k e = fibreMid V q l e' at hm
  set y := edgePoint e.1.1 e.1.2 (((gapIndex p k e.1.1 : ℝ) + 1 / 2) / edgeGaps x t' e.1.1 e.1.2)
  have hy : y = _ := placeMap_injective h.label_injective _ hm
  have hlev : ∀ {p : Position x t'} {k : Fin 7} (hk : IsBetween p k) (e : CrossingEdge k),
      edgePoint e.1.1 e.1.2 (((gapIndex p k e.1.1 : ℝ) + 1 / 2) / edgeGaps x t' e.1.1 e.1.2) ∈
          room p k ∧
        discLevel x t' k (edgePoint e.1.1 e.1.2
          (((gapIndex p k e.1.1 : ℝ) + 1 / 2) / edgeGaps x t' e.1.1 e.1.2)) =
            (p k : ℕ) + 1 / 2 := by
    intro p k hk e
    obtain ⟨hr₀, hr₁⟩ := gapRatio_mem_Ioo h hk e (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    have hd := discWeight_sub_eq_edgeGaps h.numbers (hk.1.trans hk.2) e
    have hg := cast_gapIndex p e.2.1
    have hn : (edgeGaps x t' e.1.1 e.1.2 : ℝ) ≠ 0 := fun g => by simp [g] at hr₀
    set r := ((gapIndex p k e.1.1 : ℝ) + 1 / 2) / edgeGaps x t' e.1.1 e.1.2 with hr
    have hr' : r * edgeGaps x t' e.1.1 e.1.2 = (gapIndex p k e.1.1 : ℝ) + 1 / 2 :=
      div_mul_cancel₀ _ hn
    rw [← hd] at hr'
    have hl' : discLevel x t' k (edgePoint e.1.1 e.1.2 r) = (p k : ℕ) + 1 / 2 := by
      simp [discLevel_eq_sum, edgePoint, Pi.single_apply, add_mul, Finset.sum_add_distrib]
      linarith
    refine ⟨⟨⟨fun b => ?_, by simp [edgePoint, Finset.sum_add_distrib]⟩, ?_⟩, hl'⟩
    · simp only [edgePoint, Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith
    · rw [hl', mem_Icc]; constructor <;> linarith
  obtain ⟨hp₁, hp₂⟩ := hlev hk e
  obtain ⟨hq₁, hq₂⟩ := hlev hl e'
  rw [← hy] at hq₁ hq₂
  obtain rfl : l = k := eq_of_mem_room h.numbers hk hp₁ (level_mem_of_mem_room hl hq₁).1
    (level_mem_of_mem_room hl hq₁).2
  have hpq : (p l : ℕ) = q l := by exact_mod_cast (show ((p l : ℕ) : ℝ) = (q l : ℕ) by linarith)
  exact Room.ext' h.numbers
    (congrArg (Sigma.mk t') (eq_of_between h.numbers hk (Fin.ext hpq) hne hne').symm)

/-- The corners of one middle polygon are different. -/
theorem fibreMid_injective (r : Room x) : Function.Injective (fibreMid V r.pos r.typ) :=
  fun e e' hm => by
    obtain ⟨f, hf⟩ := exists_flip_of_fibreMid_eq h r.between hm
    exact congrArg Prod.fst (fibreEnd_injective h r.between r.nonempty (hf true))

/-- A flag is known from its room and the corners of its side. -/
theorem RoomFlag.eq_of_mid {φ ψ : RoomFlag x} (hr : φ.room = ψ.room) (hm : φ.mid V = ψ.mid V)
    (ho : φ.otherMid V = ψ.otherMid V) : φ = ψ := by
  obtain ⟨r, e, a, h₁, h₂⟩ := φ
  obtain ⟨r', e', a', h₁', h₂'⟩ := ψ
  obtain rfl : r = r' := hr
  obtain rfl : e = e' := fibreMid_injective h r hm
  have ho' := fibreMid_injective h r ho
  obtain ⟨-, hav, -, -⟩ := RoomFlag.otherEdge_spec ⟨r, e, a', h₁', h₂'⟩
  obtain ⟨-, -, hcov, -⟩ := RoomFlag.otherEdge_spec ⟨r, e, a, h₁, h₂⟩
  have : a' = a := by
    rcases hcov a' with g | g | g | g | g
    · exact g
    · exact absurd g h₁'
    · exact absurd g h₂'
    · exact absurd (g.trans (congrArg (fun d => d.1.1) ho')) hav.1
    · exact absurd (g.trans (congrArg (fun d => d.1.2) ho')) hav.2
  subst this
  rfl

/-- The two corners of a side span the face of the side. -/
theorem RoomFlag.mem_range_of_isAcross {φ ψ : RoomFlag x} (hacr : φ.IsAcross ψ V) {b : Fin 4}
    (hb : b ≠ φ.face) : V φ.room.tet b ∈ range (V ψ.room.tet) := by
  have key : ∀ (a c : RoomFlag x), a.mid V = c.mid V →
      V a.room.tet a.edge.1.1 ∈ range (V c.room.tet) ∧
        V a.room.tet a.edge.1.2 ∈ range (V c.room.tet) := by
    intro a c hm
    rcases eq_or_swap_of_edgePoint_eq h.label_injective a.edge.ne c.edge.ne
      (gapRatio_mem_Ioo h a.room.between a.edge (σ := 1 / 2) (by norm_num)) hm with g | g <;>
      exact ⟨⟨_, g.1.symm⟩, ⟨_, g.2.1.symm⟩⟩
  obtain ⟨k₁, k₂⟩ := key φ ψ hacr.2.1.symm
  obtain ⟨k₃, k₄⟩ := key φ.changeVertex ψ.changeVertex hacr.2.2.symm
  rcases φ.otherEdge_spec.2.2.1 b with g | g | g | g | g
  · exact absurd g hb
  all_goals subst g
  exacts [k₁, k₂, k₃, k₄]

variable (htwo : IsTriangleAtMostTwo V)
include htwo

/-- **The flag across a side is unique.** -/
theorem RoomFlag.eq_of_isAcross {φ ψ ψ' : RoomFlag x} (hψ : φ.IsAcross ψ V)
    (hψ' : φ.IsAcross ψ' V) : ψ = ψ' := by
  have ht : ψ'.room.tet = ψ.room.tet :=
    htwo _ _ _ φ.face hψ'.1 hψ.1 (fun b hb => mem_range_of_isAcross h hψ' hb)
      fun b hb => mem_range_of_isAcross h hψ hb
  have hr : ψ'.room = ψ.room :=
    Room.eq_of_fibreMid_eq h ht (hψ.2.1.trans hψ'.2.1.symm)
  exact eq_of_mid h hr.symm (hψ.2.1.trans hψ'.2.1.symm) (hψ.2.2.trans hψ'.2.2.symm)

omit htwo h

open scoped Classical in
/-- The flag across a side; the flag itself on the boundary. -/
def RoomFlag.across (V : τ → Fin 4 → Fin N) (φ : RoomFlag x) : RoomFlag x :=
  if he : ∃ ψ, φ.IsAcross ψ V then he.choose else φ

/-- On the boundary nothing is across, elsewhere the flag across is. -/
theorem RoomFlag.across_cases (V : τ → Fin 4 → Fin N) (φ : RoomFlag x) :
    φ.IsAcross (φ.across V) V ∨ φ.across V = φ ∧ ∀ ψ, ¬φ.IsAcross ψ V := by
  unfold across
  split_ifs with he
  · exact Or.inl he.choose_spec
  · exact Or.inr ⟨rfl, not_exists.1 he⟩

include h htwo

/-- The flag across is found by its property. -/
theorem RoomFlag.across_eq {φ ψ : RoomFlag x} (hψ : φ.IsAcross ψ V) : φ.across V = ψ :=
  (φ.across_cases V).elim (fun g => eq_of_isAcross h htwo g hψ) fun g => absurd hψ (g.2 ψ)

/-- **The cellular surface of the middle polygons.** -/
def baseSurface : Bundle.FlagSurface (RoomFlag x) where
  sv := RoomFlag.changeVertex
  se := RoomFlag.changeEdge
  sf := RoomFlag.across V
  sv_sv := RoomFlag.changeVertex_changeVertex
  se_se := RoomFlag.changeEdge_changeEdge
  sf_sf φ := (φ.across_cases V).elim (fun g => RoomFlag.across_eq h htwo g.symm)
    fun g => by rw [g.1, g.1]
  sv_ne := RoomFlag.changeVertex_ne
  se_ne := RoomFlag.changeEdge_ne
  sv_sf φ := by
    rcases φ.across_cases V with g | ⟨g, hno⟩
    · exact (RoomFlag.across_eq h htwo g.changeVertex).symm
    · rcases φ.changeVertex.across_cases V with g' | ⟨g', -⟩
      · have := g'.changeVertex
        rw [RoomFlag.changeVertex_changeVertex] at this
        exact absurd this (hno _)
      · rw [g, g']
  eq_of_cells φ ψ h₀ h₁ h₂ := by
    classical
    have inv : ∀ {α : Type} (F : RoomFlag x → α) {R : RoomFlag x → RoomFlag x → Prop},
        (∀ a b, R a b → F a = F b) → ∀ {a b}, Relation.EqvGen R a b → F a = F b := by
      intro α F R hR a b hab
      induction hab with
      | rel a b hab => exact hR a b hab
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    have hacr : ∀ a : RoomFlag x, (a.across V).mid V = a.mid V ∧
        (a.across V).otherMid V = a.otherMid V := fun a =>
      (a.across_cases V).elim (fun g => g.2) fun g => by rw [g.1]; exact ⟨rfl, rfl⟩
    have hroom : φ.room = ψ.room := inv RoomFlag.room
      (fun a b g => by rcases g with rfl | rfl <;> rfl) h₂
    have hmid : φ.mid V = ψ.mid V := inv (fun a => a.mid V)
      (fun a b g => by rcases g with rfl | rfl; exacts [rfl, (hacr a).1.symm]) h₀
    have hpair : ({φ.mid V, φ.otherMid V} : Finset (Fin N → ℝ)) =
        {ψ.mid V, ψ.otherMid V} := inv (fun a => {a.mid V, a.otherMid V})
      (fun a b g => by
        rcases g with rfl | rfl
        · rw [RoomFlag.otherMid_changeVertex]
          exact Finset.pair_comm _ _
        · rw [(hacr a).1, (hacr a).2]) h₁
    have hne : φ.otherMid V ≠ φ.mid V := fun g =>
      φ.otherEdge_spec.1 (fibreMid_injective h φ.room g)
    have hmem : φ.otherMid V ∈ ({ψ.mid V, ψ.otherMid V} : Finset (Fin N → ℝ)) :=
      hpair ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact RoomFlag.eq_of_mid h hroom hmid (hmem.resolve_left fun g => hne (g.trans hmid.symm))

omit htwo

/-- **At most `64` flags to a disc.** -/
theorem card_roomFlag_le [Fintype τ] :
    Nat.card (RoomFlag x) ≤ 64 * ∑ t, ∑ k : Fin 10, x (t, k) := by
  classical
  have hr : Nat.card (Room x) ≤ ∑ t, ∑ k : Fin 10, x (t, k) := by
    refine le_trans (Nat.card_le_card_of_injective
      (β := Σ t, {p : Position x t // (cutBody (positionCuts p)).Nonempty ∧ ∃ k, IsBetween p k})
      (fun r => ⟨r.tet, r.pos, r.nonempty, r.typ, r.between⟩) fun r r' he => ?_) ?_
    · exact Room.ext' h.numbers (congrArg (fun a => (⟨a.1, a.2.1⟩ : Σ t, Position x t)) he)
    · rw [Nat.card_sigma]
      exact Finset.sum_le_sum fun t _ => card_between_le h t
  refine le_trans (Nat.card_le_card_of_injective
    (fun φ : RoomFlag x => (φ.room, φ.edge.1, φ.face)) fun φ ψ he => ?_) ?_
  · obtain ⟨r, ⟨e, he₁⟩, a, h₁, h₂⟩ := φ
    obtain ⟨r', ⟨e', he₂⟩, a', h₁', h₂'⟩ := ψ
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rfl
  · simp only [Nat.card_prod, Nat.card_fin]
    linarith

end LowDimensionalTopology.Tower
