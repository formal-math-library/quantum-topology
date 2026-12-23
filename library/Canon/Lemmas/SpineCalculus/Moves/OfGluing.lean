/-
Glued tetrahedra from a pairing of sides and a map of each tetrahedron.
-/
import Canon.Lemmas.SpineCalculus.Moves.CellMaps
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.QuantumHyperbolic.DTriangulation

/-!
# Glued tetrahedra from a pairing and maps

A pairing of the sides of finitely many tetrahedra lists the two sides of each face once the
sides are counted. If maps of the tetrahedra into a Hausdorff space give a bijection from the
glued space, they make that space triangulated by glued tetrahedra without ideal vertices, with
these maps, these neighbours and these gluing maps.

## Main definitions

* `SpineCalculus.triangulationOfGluing`: the triangulation of a pairing with maps.
-/

noncomputable section

open Function TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {τ : Type} [Fintype τ] (g : TetrahedralGluing τ)

/-- The number of a side in a count of all sides. -/
def sideRank : τ × Fin 4 → ℕ :=
  fun x => Fintype.equivFin _ x

/-- Different sides have different numbers. -/
theorem sideRank_injective : Injective (sideRank (τ := τ)) :=
  Fin.val_injective.comp (Fintype.equivFin _).injective

/-- The faces of a pairing: the sides that come before their partners. -/
abbrev PairFace : Type :=
  {x : τ × Fin 4 // sideRank x < sideRank (g.partner x)}

/-- The two sides of a face of a pairing. -/
def pairSide : PairFace g × Bool ≃ τ × Fin 4 :=
  Equiv.ofBijective (fun z => if z.2 then g.partner z.1.1 else z.1.1) <| by
    constructor
    · rintro ⟨⟨x, hx⟩, _ | _⟩ ⟨⟨y, hy⟩, _ | _⟩ h <;>
        simp only [Bool.false_eq_true, if_false, if_true] at h
      · subst h; rfl
      · subst h; rw [g.partner_partner] at hx; omega
      · subst h; rw [g.partner_partner] at hy; omega
      · obtain rfl : x = y := by simpa [g.partner_partner] using congrArg g.partner h
        rfl
    · intro x
      obtain h | h := lt_or_gt_of_ne (sideRank_injective.ne (g.partner_ne x).symm)
      · exact ⟨(⟨x, h⟩, false), rfl⟩
      · exact ⟨(⟨g.partner x, by rwa [g.partner_partner]⟩, true), g.partner_partner x⟩

/-- The first side of a face of a pairing. -/
theorem pairSide_false (f : PairFace g) : pairSide g (f, false) = f.1 := rfl

/-- The second side of a face of a pairing. -/
theorem pairSide_true (f : PairFace g) : pairSide g (f, true) = g.partner f.1 := rfl

variable (F : τ → stdSimplex ℝ (Fin 4) → M)

/-- The map of the disjoint tetrahedra into the space, as a map of truncated tetrahedra. -/
def pieceMap (p : Σ _ : τ, TuraevViro.truncatedTetrahedron fun _ => (False : Prop)) : M :=
  F p.1 ⟨p.2.1, p.2.2.1⟩

variable {F}

omit [TopologicalSpace M] in
/-- Glued points have one image. -/
theorem pieceMap_eq_of_glueStep
    (hglue : ∀ p q, g.Glued p q → F p.1 p.2 = F q.1 q.2)
    {p q : Σ _ : τ, TuraevViro.truncatedTetrahedron fun _ => (False : Prop)}
    (h : GlueStep (pairSide g) (fun f => g.vertexMap f.1) (fun _ _ => False) p q) :
    pieceMap F p = pieceMap F q := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  refine hglue ⟨p.1, p.2.1, p.2.2.1⟩ ⟨q.1, q.2.1, q.2.2.1⟩ ⟨f.1.2, h2, ?_, fun c => ?_⟩
  · show (g.partner (p.1, f.1.2)).1 = q.1
    rw [show (p.1, f.1.2) = f.1 from Prod.ext h1 rfl]
    exact h3.symm
  · show q.2.1 (g.vertexMap (p.1, f.1.2) c) = p.2.1 c
    rw [show (p.1, f.1.2) = f.1 from Prod.ext h1 rfl, h4]
    simp

omit [TopologicalSpace M] in
/-- The map from the glued space of the faces is bijective when that of the pairing is. -/
theorem pieceMap_bijective
    (hglue : ∀ p q, g.Glued p q → F p.1 p.2 = F q.1 q.2)
    (hbij : Bijective (Quot.lift (fun p => F p.1 p.2) hglue : g.space → M)) :
    Bijective (Quot.lift (pieceMap F) fun _ _ h => pieceMap_eq_of_glueStep g hglue h :
      GluedSpace (pairSide g) (fun f => g.vertexMap f.1) (fun _ _ => False) → M) := by
  let lift : (Σ _ : τ, stdSimplex ℝ (Fin 4)) →
      GluedSpace (pairSide g) (fun f => g.vertexMap f.1) (fun _ _ => False) :=
    fun p => Quot.mk _ ⟨p.1, p.2.1, p.2.2, fun _ h => h.elim⟩
  have hlift : ∀ p q, g.Glued p q → lift p = lift q := by
    rintro ⟨t, x⟩ ⟨u, y⟩ ⟨a, ha, hu, hc⟩
    obtain ⟨⟨f, b⟩, hz⟩ := (pairSide g).surjective (t, a)
    cases b
    · rw [pairSide_false] at hz
      refine Quot.sound ⟨f, by rw [pairSide_false, hz], ?_, ?_, ?_⟩
      · show (x : Fin 4 → ℝ) (pairSide g (f, false)).2 = 0
        rw [pairSide_false, hz]; exact ha
      · show u = (pairSide g (f, true)).1
        rw [pairSide_true, hz]; exact hu.symm
      · funext c
        have := hc ((g.vertexMap (t, a)).symm c)
        rw [Equiv.apply_symm_apply] at this
        show (y : Fin 4 → ℝ) c = (x : Fin 4 → ℝ) ((g.vertexMap f.1).symm c)
        rw [hz]
        exact this
    · rw [pairSide_true] at hz
      have hf : g.partner (t, a) = f.1 := by rw [← hz, g.partner_partner]
      have hg : g.vertexMap f.1 = (g.vertexMap (t, a))⁻¹ := by rw [← hf, g.vertexMap_partner]
      refine (Quot.sound ⟨f, ?_, ?_, ?_, ?_⟩).symm
      · show u = (pairSide g (f, false)).1
        rw [pairSide_false, ← hf]; exact hu.symm
      · show (y : Fin 4 → ℝ) (pairSide g (f, false)).2 = 0
        rw [pairSide_false, ← hf, ← g.vertexMap_self, hc]; exact ha
      · show t = (pairSide g (f, true)).1
        rw [pairSide_true, hz]
      · funext c
        show (x : Fin 4 → ℝ) c = (y : Fin 4 → ℝ) ((g.vertexMap f.1).symm c)
        rw [hg]
        exact (hc c).symm
  have hcomm : ∀ z : g.space, Quot.lift (pieceMap F)
      (fun _ _ h => pieceMap_eq_of_glueStep g hglue h) (Quot.lift lift hlift z) =
        Quot.lift (fun p => F p.1 p.2) hglue z := by
    rintro ⟨p⟩; rfl
  have hsurj : Surjective (Quot.lift lift hlift : g.space → _) := by
    rintro ⟨p⟩
    exact ⟨Quot.mk _ ⟨p.1, p.2.1, p.2.2.1⟩, rfl⟩
  refine ⟨fun a b hab => ?_, fun m => ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj a
    obtain ⟨b, rfl⟩ := hsurj b
    exact congrArg _ (hbij.1 ((hcomm a).symm.trans (hab.trans (hcomm b))))
  · obtain ⟨z, rfl⟩ := hbij.2 m
    exact ⟨_, hcomm z⟩

variable [T2Space M]

/-- The triangulation without ideal vertices of a pairing and maps of its tetrahedra that give a
bijection from the glued space. -/
@[reducible]
def triangulationOfGluing (hF : ∀ t, Continuous (F t))
    (hglue : ∀ p q, g.Glued p q → F p.1 p.2 = F q.1 q.2)
    (hbij : Bijective (Quot.lift (fun p => F p.1 p.2) hglue : g.space → M)) :
    GluedTetrahedra M :=
  letI : Fintype (PairFace g) := Fintype.ofFinite _
  gluedOfMaps (pairSide g) (fun f => g.vertexMap f.1)
    (fun f => by rw [pairSide_false, pairSide_true, g.vertexMap_self]) F hF
    (fun f x y hx hy => pieceMap_eq_of_glueStep g hglue
      (p := ⟨_, x.1, x.2, fun _ h => h.elim⟩) (q := ⟨_, y.1, y.2, fun _ h => h.elim⟩)
      ⟨f, rfl, hx, rfl, hy⟩)
    (fun m => by
      obtain ⟨z, rfl⟩ := (pieceMap_bijective g hglue hbij).2 m
      induction z using Quot.ind with | mk p => exact ⟨p.1, ⟨p.2.1, p.2.2.1⟩, rfl⟩)
    fun t u x y h => (pieceMap_bijective g hglue hbij).1 h

variable {g} {hF : ∀ t, Continuous (F t)}
  {hglue : ∀ p q, g.Glued p q → F p.1 p.2 = F q.1 q.2}
  {hbij : Bijective (Quot.lift (fun p => F p.1 p.2) hglue : g.space → M)}

/-- The neighbours in the triangulation of a pairing are the partners. -/
theorem neighbourSide_triangulationOfGluing (t : τ) (a : Fin 4) :
    (triangulationOfGluing g hF hglue hbij).neighbourSide t a = g.partner (t, a) := by
  obtain ⟨⟨f, b⟩, hz⟩ := (pairSide g).surjective (t, a)
  change (pairSide g) (((pairSide g).symm (t, a)).1, !((pairSide g).symm (t, a)).2) = _
  rw [← hz, Equiv.symm_apply_apply]
  cases b
  · rw [Bool.not_false, pairSide_false, pairSide_true]
  · rw [Bool.not_true, pairSide_false, pairSide_true, g.partner_partner]

/-- The gluing maps in the triangulation of a pairing are its maps of vertices. -/
theorem gluingPerm_triangulationOfGluing (t : τ) (a : Fin 4) :
    (triangulationOfGluing g hF hglue hbij).gluingPerm t a = g.vertexMap (t, a) := by
  obtain ⟨⟨f, b⟩, hz⟩ := (pairSide g).surjective (t, a)
  change (if ((pairSide g).symm (t, a)).2 then (g.vertexMap ((pairSide g).symm (t, a)).1.1).symm
    else g.vertexMap ((pairSide g).symm (t, a)).1.1) = _
  rw [← hz, Equiv.symm_apply_apply]
  cases b
  · rw [if_neg (by simp), pairSide_false]
  · rw [if_pos rfl, pairSide_true, g.vertexMap_partner]
    rfl

end SpineCalculus

end
