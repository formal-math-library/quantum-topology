/-
The Turaev surface of a link diagram.
-/
import Canon.Lemmas.CombinatorialMap.Components
import Canon.Lemmas.CombinatorialMap.Realization.Genus
import Canon.Lemmas.Diagram.ConnectSumSplit
import Canon.Lemmas.TuraevGenus.RibbonGraph

/-!
# The Turaev surface of a link diagram

The Turaev surface of a link diagram is made of the diagram, as a graph with the crossings as
vertices, and of a disc for each circle of the all-`A` and of the all-`B` state.  The disc of a
circle is glued along the arcs of the diagram through which the circle runs.  Here the surface is
glued from triangles, and its genus is found.

## Main definitions and results

* `Diagram.PD.TuraevSurface`: the Turaev surface.
* `Diagram.PD.IsConnected.exists_isOfType_turaevSurface`: for a connected diagram with a crossing
  it is a closed connected orientable surface, whose genus is the Turaev genus.
-/

namespace FlagSpace

variable {Φ Ψ : Type*} {σ : Fin 3 → Equiv.Perm Φ} {τ : Fin 3 → Equiv.Perm Ψ}

/-- The glued space after a renaming of the triangles. -/
def congr (e : Φ ≃ Ψ) (h : ∀ i x, e (σ i x) = τ i (e x)) : FlagSpace σ ≃ₜ FlagSpace τ where
  toFun := desc (fun x t => mk τ (e x) t) fun i x t ht => by rw [h, mk_apply _ ht]
  invFun := desc (fun y t => mk σ (e.symm y) t) fun i y t ht => by
    rw [← mk_apply (e.symm y) ht, ← e.symm_apply_apply (σ i (e.symm y)), h, e.apply_symm_apply]
  left_inv p := by
    obtain ⟨x, t, rfl⟩ := exists_mk p
    simp
  right_inv p := by
    obtain ⟨x, t, rfl⟩ := exists_mk p
    simp
  continuous_toFun := continuous_desc _ fun x => continuous_mk (e x)
  continuous_invFun := continuous_desc _ fun y => continuous_mk (e.symm y)

end FlagSpace

namespace Diagram

namespace PD

/-- The triangles of the Turaev surface and their neighbours.  The end `d` of an arc at a crossing
lies on a circle of the all-`A` state and on a circle of the all-`B` state.  It is a side of the
triangle `(d, false)` in the disc of the former and of the triangle `(d, true)` in the disc of the
latter, whose corners are the crossing, the middle of the arc and the centre of the disc.  The
neighbours of a triangle are, in the same disc, at the other end of the arc and at the arc that
follows on the circle at the crossing, and the triangle at `d` in the other disc. -/
def turaevChange (D : PD) : Fin 3 → Equiv.Perm (D.Dart × Bool)
  | 0 => Function.Involutive.toPerm (fun x => (D.edge x.1, x.2)) fun x => by simp [D.edge_edge]
  | 1 => Function.Involutive.toPerm (fun x => (D.smooth (fun _ => x.2) x.1, x.2)) fun x => by
      simp [D.smooth_involutive (fun _ => x.2) x.1]
  | 2 => Function.Involutive.toPerm (fun x => (x.1, !x.2)) fun x => by simp

/-- The Turaev surface of a link diagram, without the spheres of the components that have no
crossing: the diagram with a disc glued to each circle of the all-`A` state and of the all-`B`
state. -/
abbrev TuraevSurface (D : PD) : Type :=
  FlagSpace D.turaevChange

variable {D : PD} {χ : D.Dart → Bool}

/-- The rotation about the crossings in the Turaev surface, oriented by a checkerboard colouring:
it follows a circle of the all-`A` state at the darts of one colour and a circle of the all-`B`
state at those of the other. -/
def turaevRot (hχ : D.IsCheckerboardColouring χ) : Equiv.Perm D.Dart where
  toFun d := D.smooth (fun _ => !χ d) d
  invFun d := D.smooth (fun _ => χ d) d
  left_inv d := by
    show D.smooth (fun _ => χ (D.smooth _ d)) (D.smooth _ d) = d
    rw [hχ.apply_smooth]
    exact D.smooth_involutive _ d
  right_inv d := by
    show D.smooth (fun _ => !χ (D.smooth _ d)) (D.smooth _ d) = d
    rw [hχ.apply_smooth, Bool.not_not]
    exact D.smooth_involutive _ d

theorem sameCycle_turaevRot_rotPerm (hχ : D.IsCheckerboardColouring χ) (d : D.Dart) :
    (turaevRot hχ).SameCycle d (D.rotPerm d) := by
  obtain ⟨c, i⟩ := d
  by_cases h : D.isOver (c, i) = !χ (c, i)
  · exact ⟨1, if_pos h⟩
  · refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
    have h' : ¬ D.isOver (c, i + 1) = !χ (c, i + 1) := by
      rw [D.isOver_rot, hχ.apply_add_one]
      simpa using h
    exact (if_neg h').trans (congrArg (Prod.mk c) (add_sub_cancel_right i 1))

/-- The cycles of the rotation are the crossings. -/
theorem sameCycle_turaevRot_iff (hχ : D.IsCheckerboardColouring χ) (d d' : D.Dart) :
    (turaevRot hχ).SameCycle d d' ↔ d.1 = d'.1 := by
  constructor
  · exact CombinatorialMapB.eq_of_sameCycle (o := Prod.fst) fun d => D.smooth_fst _ d
  · obtain ⟨c, i⟩ := d
    obtain ⟨c', j⟩ := d'
    rintro (rfl : c = c')
    have key : ∀ i, (turaevRot hχ).SameCycle (c, 0) (c, i) := fun i =>
      Quotient.exact (s := Equiv.Perm.SameCycle.setoid (turaevRot hχ))
        (CombinatorialMapB.eq_of_sameCycle
          (o := Quotient.mk (Equiv.Perm.SameCycle.setoid (turaevRot hχ)))
          (fun d => Quotient.sound (sameCycle_turaevRot_rotPerm hχ d).symm)
          (D.sameCycle_rotPerm c i))
    exact (key i).symm.trans (key j)

/-- The walk around the faces follows the circles of the two states. -/
theorem turaevRot_inv_mul_edgePerm_pow (hχ : D.IsCheckerboardColouring χ) (d : D.Dart) (n : ℕ) :
    (((turaevRot hχ)⁻¹ * D.edgePerm) ^ n) d =
      ((D.smoothPerm (fun _ => !χ d) * D.edgePerm) ^ n) d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : χ d = χ (((D.smoothPerm (fun _ => !χ d) * D.edgePerm) ^ n) d) :=
      CombinatorialMapB.eq_of_sameCycle (hχ.apply_smoothPerm_mul_edgePerm _) ⟨n, rfl⟩
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply _ (_ ^ n)]
    generalize ((D.smoothPerm (fun _ => !χ d) * D.edgePerm) ^ n) d = x at h ⊢
    show D.smooth (fun _ => χ (D.edge x)) (D.edge x) = D.smooth (fun _ => !χ d) (D.edge x)
    rw [hχ.2, h]

/-- The cycles of this walk are the circles of the two states. -/
theorem sameCycle_turaevRot_inv_mul_edgePerm_iff (hχ : D.IsCheckerboardColouring χ)
    (d d' : D.Dart) : ((turaevRot hχ)⁻¹ * D.edgePerm).SameCycle d d' ↔
      χ d = χ d' ∧ D.dartCircle (fun _ => !χ d) d = D.dartCircle (fun _ => !χ d) d' := by
  have h1 : ((turaevRot hχ)⁻¹ * D.edgePerm).SameCycle d d' ↔
      (D.smoothPerm (fun _ => !χ d) * D.edgePerm).SameCycle d d' := by
    constructor
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      exact ⟨n, (turaevRot_inv_mul_edgePerm_pow hχ d n).symm.trans hn⟩
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      exact ⟨n, (turaevRot_inv_mul_edgePerm_pow hχ d n).trans hn⟩
  have h2 : ∀ d', (D.smoothPerm (fun _ => !χ d) * D.edgePerm).SameCycle d d' → χ d = χ d' :=
    fun _ => CombinatorialMapB.eq_of_sameCycle (hχ.apply_smoothPerm_mul_edgePerm _)
  rw [h1, D.dartCircle_eq_iff]
  refine ⟨fun h => ⟨h2 _ h, Or.inl h⟩, fun ⟨h, h'⟩ => h'.resolve_right fun h' => ?_⟩
  have h3 : χ d = χ (D.edge d') := h2 _ h'
  rw [hχ.2, ← h] at h3
  simp at h3

/-- The Turaev surface, oriented by a checkerboard colouring, as a combinatorial map: its vertices
are the crossings, its edges the arcs and its faces the circles of the two states. -/
def turaevMap (hχ : D.IsCheckerboardColouring χ) (hl : D.loops = 0) :
    CombinatorialMapB D.Dart D.Crossing D.Edge (Σ b : Bool, D.Circle fun _ => b) where
  rot := turaevRot hχ
  flip := D.edgePerm
  vert := Prod.fst
  edge := D.edgeOf
  face d := ⟨!χ d, D.dartCircle _ d⟩
  flip_flip := D.edge_edge
  flip_ne := D.edge_ne
  vert_surjective c := ⟨(c, 0), rfl⟩
  edge_surjective e := by
    have : IsEmpty (Fin D.loops) := hl ▸ Fin.isEmpty
    obtain e | l := e
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep e
      exact ⟨d, rfl⟩
    · exact isEmptyElim l
  face_surjective f := by
    have : IsEmpty (Fin D.loops) := hl ▸ Fin.isEmpty
    obtain ⟨b, C⟩ := f
    obtain ⟨d, rfl⟩ | ⟨l, -⟩ := D.exists_eq_dartCircle_or_eq_loopCircle _ C
    · by_cases h : b = !χ d
      · subst h
        exact ⟨d, rfl⟩
      · obtain rfl : b = !χ (D.edge d) := by simpa [hχ.2] using h
        exact ⟨D.edge d, congrArg (Sigma.mk _) (D.dartCircle_edge _ d)⟩
    · exact isEmptyElim l
  vert_eq_iff d d' := (sameCycle_turaevRot_iff hχ d d').symm
  edge_eq_iff d d' := Sum.inl_injective.eq_iff.trans Quotient.eq
  face_eq_iff d d' := by
    rw [sameCycle_turaevRot_inv_mul_edgePerm_iff]
    constructor
    · intro h
      have h1 : χ d = χ d' := by simpa using congrArg Sigma.fst h
      rw [← h1] at h
      exact ⟨h1, eq_of_heq (Sigma.mk.inj h).2⟩
    · rintro ⟨h1, h2⟩
      rw [← h1, h2]

/-- The genus of this map is the Turaev genus. -/
theorem hasGenus_turaevMap (hχ : D.IsCheckerboardColouring χ) (hl : D.loops = 0)
    (hD : D.IsConnected) (c₀ : D.Crossing) {g : ℕ} (hg : D.turaevGenus = g) :
    (turaevMap hχ hl).HasGenus g := by
  have h1 : ∀ d d' : D.Dart, d.1 = d'.1 →
      (turaevMap hχ hl).component d = (turaevMap hχ hl).component d' := fun d d' h =>
    CombinatorialMapB.eq_of_sameCycle (turaevMap hχ hl).component_rot
      ((sameCycle_turaevRot_iff hχ d d').2 h)
  have h2 : ∀ d : D.Dart, (turaevMap hχ hl).component d =
      (turaevMap hχ hl).component (c₀, 0) := fun d => by
    refine (h1 d (d.1, 0) rfl).trans ?_
    generalize d.1 = c
    induction (hD.loops_eq_zero_and_reflTransGen c₀).2 c with
    | refl => rfl
    | @tail b _ _ h ih =>
      obtain ⟨i, rfl⟩ := h
      exact (h1 (_, 0) (D.edge (b, i)) rfl).trans
        (((turaevMap hχ hl).component_flip (b, i)).trans ((h1 (b, i) (b, 0) rfl).trans ih))
  refine ⟨⟨(c₀, 0)⟩, fun d d' => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := Quotient.exact' ((h2 d').trans (h2 d).symm)
    exact ⟨s.1, s.2, hs⟩
  · have hE := Published3.CombinatorialMap.NormalMulticurve.card_eq_two_mul_card
      (turaevMap hχ hl)
    rw [Nat.card_eq_fintype_card, D.fintype_card_dart] at hE
    rw [Nat.card_fin, Nat.card_eq_fintype_card (α := Σ b : Bool, _), Fintype.card_sigma,
      Fintype.sum_bool, card_circle, card_circle]
    have h3 := hD.two_mul_turaevGenus
    omega

/-- The Turaev surface is the surface of this map. -/
def turaevSurfaceHomeomorph (hχ : D.IsCheckerboardColouring χ) (hl : D.loops = 0) :
    D.TuraevSurface ≃ₜ (turaevMap hχ hl).Realization :=
  FlagSpace.congr
    (Function.Involutive.toPerm (fun x : D.Dart × Bool => (x.1, x.2 != χ x.1)) fun x => by simp)
    fun i x => by
      obtain ⟨d, b⟩ := x
      match i with
      | 0 =>
        show (D.edge d, b != χ (D.edge d)) = (D.edge d, !(b != χ d))
        rw [hχ.2]
        simp
      | 1 =>
        show (D.smooth (fun _ => b) d, b != χ (D.smooth (fun _ => b) d)) =
          (turaevMap hχ hl).flagChange 1 (d, b != χ d)
        rw [hχ.apply_smooth]
        obtain rfl | rfl : b = !χ d ∨ b = χ d := by cases b <;> simp
        · rw [Bool.not_bne_self, bne_self_eq_false]
          rfl
        · rw [bne_self_eq_false, Bool.bne_not_self]
          rfl
      | 2 =>
        show (d, (!b) != χ d) = (d, !(b != χ d))
        simp

/-- **The Turaev surface of a connected diagram with a crossing is a closed connected orientable
surface, and its genus is the Turaev genus of the diagram.** -/
theorem IsConnected.exists_isOfType_turaevSurface (hD : D.IsConnected) (hc : 0 < D.numCrossings) :
    ∃ g : ℕ, D.turaevGenus = g ∧ Surface.IsOfType D.TuraevSurface g 0 0 := by
  obtain ⟨χ, hχ⟩ := D.exists_isCheckerboardColouring
  obtain ⟨g, hg⟩ := Int.eq_ofNat_of_zero_le D.turaevGenus_nonneg
  have hl := (hD.loops_eq_zero_and_reflTransGen ⟨0, hc⟩).1
  exact ⟨g, hg, ((CombinatorialMapB.hasGenus_iff_isOfType _ g).1
    (hasGenus_turaevMap hχ hl hD ⟨0, hc⟩ hg)).of_homeomorph (turaevSurfaceHomeomorph hχ hl).symm⟩

end PD

end Diagram
