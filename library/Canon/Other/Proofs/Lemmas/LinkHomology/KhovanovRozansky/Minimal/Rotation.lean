import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Ends
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Diagram

/-!
# Renamings of marks

A bijection of the marks of two markings of one diagram that keeps the marks at the slots and the
arcs relabels the markings. Turning circles is such a renaming: it keeps every edge and circle and
can move the first arc of a circle to any of its arcs.

## Main definitions

* `LinkMarking.relabellingOfMarks`: the relabelling of such a bijection;
* `LinkMarking.rotateMarks`: turning the circles.

## Main results

* `LinkMarking.exists_arc_ne_circleRow`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.LinkMarking

variable {D : LinkDiagram} {μ μ' : LinkMarking D}

/-- The relabelling of two markings of one diagram by a bijection of the marks that keeps the
slots and the arcs. -/
def relabellingOfMarks (hμ : ∀ k, 0 < μ.circleMarks k) (hμ' : ∀ k, 0 < μ'.circleMarks k)
    (σ : μ.InternalMark ≃ μ'.InternalMark)
    (hslot : ∀ y, μ'.slotVariable y = rename σ (μ.slotVariable y))
    (harc : ∀ a, a ∈ μ.arcs.map (Prod.map (rename σ) (rename σ)) ↔ a ∈ μ'.arcs) :
    Marking.Relabelling μ μ' where
  crossing := Equiv.refl _
  mark := σ
  circle :=
    haveI : IsEmpty (Marking.MarklessCircle μ) := ⟨fun f => (hμ f.1).ne' f.2⟩
    haveI : IsEmpty (Marking.MarklessCircle μ') := ⟨fun f => (hμ' f.1).ne' f.2⟩
    Equiv.equivOfIsEmpty _ _
  isPositive_crossing _ := rfl
  cornerVariable_crossing _ _ := hslot _
  arcs_perm := (List.perm_ext_iff_of_nodup (μ.nodup_arcs.map
    ((rename_injective _ σ.injective).prodMap (rename_injective _ σ.injective)))
      μ'.nodup_arcs).2 harc

/-- Such a relabelling follows the identity when it keeps the edge or circle of each mark. -/
lemma follows_relabellingOfMarks {hμ : ∀ k, 0 < μ.circleMarks k} {hμ' : ∀ k, 0 < μ'.circleMarks k}
    {σ : μ.InternalMark ≃ μ'.InternalMark}
    {hslot : ∀ y, μ'.slotVariable y = rename σ (μ.slotVariable y)}
    {harc : ∀ a, a ∈ μ.arcs.map (Prod.map (rename σ) (rename σ)) ↔ a ∈ μ'.arcs}
    (h : ∀ m, μ'.toMark (σ m) = μ.toMark m) :
    Follows (relabellingOfMarks hμ hμ' σ hslot harc) D.identityRelabelling :=
  ⟨rfl, fun m => (h m).trans (by rcases μ.toMark m with ⟨y, hy⟩ | f <;> rfl)⟩

variable (μ) (r : Fin D.numFreeCircles → ℕ)

/-- Each mark of a circle moved `r` steps on. -/
def rotateMarks : μ.InternalMark ≃ μ.InternalMark :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun f =>
    Equiv.ofBijective (fun k : Fin (μ.circleMarks f) => ⟨((k : ℕ) + r f) % μ.circleMarks f,
      Nat.mod_lt _ k.pos⟩) (Finite.injective_iff_bijective.1 fun k k' h => Fin.ext (by
        have h' : (k : ℕ) % μ.circleMarks f = (k' : ℕ) % μ.circleMarks f :=
          Nat.ModEq.add_right_cancel' (r f) (congrArg Fin.val h)
        rwa [Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k'.2] at h')))

lemma rotateMarks_inr (f : Fin D.numFreeCircles) (k : Fin (μ.circleMarks f)) :
    μ.rotateMarks r (.inr ⟨f, k⟩) =
      .inr ⟨f, ⟨((k : ℕ) + r f) % μ.circleMarks f, Nat.mod_lt _ k.pos⟩⟩ :=
  rfl

lemma toMark_rotateMarks (m : μ.InternalMark) : μ.toMark (μ.rotateMarks r m) = μ.toMark m := by
  rcases m with p | ⟨f, k⟩ <;> rfl

lemma neighbour_rotateMarks (m : μ.InternalMark) :
    μ.neighbour (μ.rotateMarks r m) = μ.rotateMarks r (μ.neighbour m) := by
  rcases m with p | ⟨f, k⟩
  · rfl
  · refine congrArg (fun i => Sum.inr (Sigma.mk f i)) (Fin.ext ?_)
    show (((k : ℕ) + r f) % μ.circleMarks f + 1) % μ.circleMarks f =
      (((k : ℕ) + 1) % μ.circleMarks f + r f) % μ.circleMarks f
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1
    omega

lemma hasArc_rotateMarks (m : μ.InternalMark) : μ.HasArc (μ.rotateMarks r m) ↔ μ.HasArc m := by
  rcases m with p | ⟨f, k⟩ <;> exact Iff.rfl

lemma rotateMarks_arcOfMark (m : μ.InternalMark) :
    Prod.map (rename (μ.rotateMarks r)) (rename (μ.rotateMarks r)) (μ.arcOfMark m) =
      μ.arcOfMark (μ.rotateMarks r m) := by
  have h := μ.neighbour_rotateMarks r m
  rcases m with p | ⟨f, k⟩
  · rw [arcOfMark, Prod.map_apply, rename_X, rename_X]
    rfl
  · rw [arcOfMark, Prod.map_apply, rename_X, rename_X, ← h]
    rfl

/-- The marking relabelled by turning its circles. -/
def rotation (hμ : ∀ k, 0 < μ.circleMarks k) : Marking.Relabelling μ μ :=
  relabellingOfMarks hμ hμ (μ.rotateMarks r)
    (fun y => by
      obtain ⟨x, k, h⟩ := μ.exists_slotVariable_eq y
      rw [h, rename_X]
      rfl)
    fun a => by
      simp only [List.mem_map]
      constructor
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨m, hm, rfl⟩ := μ.mem_arcs.1 hb
        exact μ.mem_arcs.2 ⟨_, (μ.hasArc_rotateMarks r m).2 hm, μ.rotateMarks_arcOfMark r m⟩
      · intro ha
        obtain ⟨m, hm, rfl⟩ := μ.mem_arcs.1 ha
        obtain ⟨m, rfl⟩ := (μ.rotateMarks r).surjective m
        exact ⟨_, μ.mem_arcs.2 ⟨m, (μ.hasArc_rotateMarks r m).1 hm, rfl⟩,
          μ.rotateMarks_arcOfMark r m⟩

lemma follows_rotation (hμ : ∀ k, 0 < μ.circleMarks k) :
    Follows (μ.rotation r hμ) D.identityRelabelling :=
  follows_relabellingOfMarks (μ.toMark_rotateMarks r)

/-- An arc between two marks becomes one that is not the first of its circle by turning the
circles. -/
theorem exists_arc_ne_circleRow (hμ : ∀ k, 0 < μ.circleMarks k) {j : Fin μ.arcs.length}
    {a b : μ.InternalMark} (hj : μ.arcs.get j = (X b, X a)) (hne : a ≠ b) :
    ∃ R : Marking.Relabelling μ μ, Follows R D.identityRelabelling ∧
      ∀ k, R.arc j ≠ μ.circleRow hμ k := by
  classical
  by_cases h : ∀ k, j ≠ μ.circleRow hμ k
  · refine ⟨μ.rotation 0 hμ, μ.follows_rotation 0 hμ, fun k => ?_⟩
    suffices e : (μ.rotation 0 hμ).arc j = j by rw [e]; exact h k
    refine μ.nodup_arcs.injective_get (((μ.rotation 0 hμ).get_arc j).trans ?_)
    have h₀ : ⇑(μ.rotateMarks 0) = id := by
      funext m
      rcases m with p | ⟨f, k⟩
      · rfl
      · exact congrArg (fun i => Sum.inr (Sigma.mk f i))
          (Fin.ext (Nat.mod_eq_of_lt k.2 : ((k : ℕ) + 0) % μ.circleMarks f = k))
    show Prod.map (rename (μ.rotateMarks 0)) (rename (μ.rotateMarks 0)) (μ.arcs.get j) = _
    rw [h₀, hj, Prod.map_apply, rename_X, rename_X]
    rfl
  · simp only [ne_eq, not_forall, not_not] at h
    obtain ⟨f, rfl⟩ := h
    refine ⟨μ.rotation 1 hμ, μ.follows_rotation 1 hμ, fun k e => ?_⟩
    rw [μ.circleRow_get hμ f] at hj
    obtain rfl : a = .inr ⟨f, ⟨0, hμ f⟩⟩ := (X_injective (congrArg Prod.snd hj)).symm
    obtain rfl : b = μ.neighbour (.inr ⟨f, ⟨0, hμ f⟩⟩) :=
      (X_injective (congrArg Prod.fst hj)).symm
    have hget := (μ.rotation 1 hμ).get_arc (μ.circleRow hμ f)
    rw [μ.circleRow_get hμ f, e, μ.circleRow_get hμ k] at hget
    have h := μ.arcOfMark_injective (hget.trans (μ.rotateMarks_arcOfMark 1 _))
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact hne (congrArg (fun i => Sum.inr (Sigma.mk k i)) (Fin.ext
      (congrArg Fin.val (eq_of_heq h))))

end Canon.LinkHomology.KhovanovRozansky.LinkMarking

end
