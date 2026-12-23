import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Checkerboard
import Mathlib.Data.Real.Basic

/-!
# Euler's formula from potentials

A diagram code is planar as soon as every circulation on its edges is the difference of a function
of the faces at the two sides of each edge. This is the form in which planarity is read off from
winding numbers.
-/

namespace Canon.UnorientedDiagram

open Module

variable (D : UnorientedDiagram)

/-- The real chains of edges: functions of the slots that change sign from one end of an edge to
the other. -/
def signedChains : Submodule ℝ (Fin D.numCrossings × Fin 4 → ℝ) where
  carrier := {z | ∀ x, z (D.edge x) = -z x}
  zero_mem' _ := by simp
  add_mem' hz hz' x := by simp [hz x, hz' x, add_comm]
  smul_mem' a z hz x := by simp [hz x]

/-- The net flow out of each crossing. -/
def signedBoundary : D.signedChains →ₗ[ℝ] (Fin D.numCrossings → ℝ) where
  toFun z c := ∑ s, z.1 (c, s)
  map_add' z z' := by ext c; simp [Finset.sum_add_distrib]
  map_smul' a z := by ext c; simp [Finset.mul_sum]

/-- The circulations: chains of edges with no net flow out of any crossing. -/
def circulations : Submodule ℝ (Fin D.numCrossings × Fin 4 → ℝ) :=
  (LinearMap.ker D.signedBoundary).map D.signedChains.subtype

/-- The difference across each edge of a function of the faces. -/
def faceDifference :
    (Quotient D.faceSetoid → ℝ) →ₗ[ℝ] (Fin D.numCrossings × Fin 4 → ℝ) where
  toFun f x := f (Quotient.mk'' (D.edge x)) - f (Quotient.mk'' x)
  map_add' f g := by ext x; simp; ring
  map_smul' a f := by ext x; simp [mul_sub]

variable {D}

theorem mem_circulations_iff {z : Fin D.numCrossings × Fin 4 → ℝ} :
    z ∈ D.circulations ↔ (∀ x, z (D.edge x) = -z x) ∧ ∀ c, ∑ s, z (c, s) = 0 := by
  constructor
  · rintro ⟨⟨w, hw⟩, hker, rfl⟩
    exact ⟨hw, fun c => congrFun hker c⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨z, h⟩, funext h', rfl⟩

variable (D)

theorem finrank_signedChains : finrank ℝ D.signedChains = 2 * D.numCrossings := by
  classical
  let L : (Fin D.numCrossings × Fin 4 → ℝ) →ₗ[ℝ] Fin D.numCrossings × Fin 4 → ℝ :=
    { toFun := fun g x => g x - g (D.edge x)
      map_add' := fun g g' => by ext x; simp; ring
      map_smul' := fun c g => by ext x; simp [mul_sub] }
  let M : (Fin D.numCrossings × Fin 4 → ℝ) →ₗ[ℝ] Fin D.numCrossings × Fin 4 → ℝ :=
    { toFun := fun g x => g x + g (D.edge x)
      map_add' := fun g g' => by ext x; simp; ring
      map_smul' := fun c g => by ext x; simp [mul_add] }
  have hkerM : LinearMap.ker M = D.signedChains := by
    ext g
    rw [LinearMap.mem_ker]
    exact ⟨fun hg x => by have := congrFun hg x; simp [M] at this; linarith,
      fun hg => funext fun x => by simp [M, hg x]⟩
  have hrangeL : LinearMap.range L = D.signedChains := by
    ext g
    constructor
    · rintro ⟨u, rfl⟩ x
      simp [L, D.edge_edge]
    · intro hg
      refine ⟨fun x => g x / 2, funext fun x => ?_⟩
      simp [L, hg x]
      ring
  let num := Fintype.equivFin (Fin D.numCrossings × Fin 4)
  -- functions that are equal at both ends of an edge correspond to those that change sign
  have hkerL : finrank ℝ (LinearMap.ker L) = finrank ℝ (LinearMap.ker M) := by
    let sgn : Fin D.numCrossings × Fin 4 → ℝ := fun x => if num x < num (D.edge x) then 1 else -1
    have hsgn : ∀ x, sgn (D.edge x) = -sgn x := fun x => by
      have hne : num x ≠ num (D.edge x) := fun h => D.edge_ne x (num.injective h).symm
      rcases lt_or_gt_of_ne hne with h | h <;> simp [sgn, D.edge_edge, h, h.not_gt]
    have hsq : ∀ x, sgn x * sgn x = 1 := fun x => by simp only [sgn]; split_ifs <;> norm_num
    let e : (Fin D.numCrossings × Fin 4 → ℝ) ≃ₗ[ℝ] (Fin D.numCrossings × Fin 4 → ℝ) :=
      { toFun := fun g x => sgn x * g x
        invFun := fun g x => sgn x * g x
        left_inv := fun g => funext fun x => by simp [← mul_assoc, hsq]
        right_inv := fun g => funext fun x => by simp [← mul_assoc, hsq]
        map_add' := fun g g' => by ext x; simp; ring
        map_smul' := fun c g => by ext x; simp; ring }
    have hmap : (LinearMap.ker L).map e.toLinearMap = LinearMap.ker M := by
      ext g
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine funext fun x => ?_
        have := congrFun hu x
        simp [L] at this
        simp [M, e, hsgn, show u (D.edge x) = u x by linarith]
      · intro hg
        refine ⟨fun x => sgn x * g x, funext fun x => ?_, funext fun x => ?_⟩
        · have := congrFun hg x
          simp [M] at this
          simp [L, hsgn, show g (D.edge x) = -g x by linarith]
        · simp [e, ← mul_assoc, hsq]
    rw [← hmap]
    exact (LinearEquiv.finrank_map_eq e _).symm
  have h := LinearMap.finrank_range_add_finrank_ker L
  rw [hrangeL, hkerL, hkerM, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  omega

theorem faceDifference_mem_circulations (f : Quotient D.faceSetoid → ℝ) :
    D.faceDifference f ∈ D.circulations := by
  have hface : ∀ y, (Quotient.mk'' (D.edge y) : Quotient D.faceSetoid) = Quotient.mk'' (D.turn y) :=
    fun y => Quotient.sound (Relation.EqvGen.rel _ _
      (Or.inl (show D.turn (D.edge (D.edge y)) = D.turn y by rw [D.edge_edge])))
  refine mem_circulations_iff.2 ⟨fun x => by simp [faceDifference, D.edge_edge], fun c => ?_⟩
  simp only [faceDifference, LinearMap.coe_mk, AddHom.coe_mk, hface, turn, Fin.sum_univ_four]
  have h3 : (3 : Fin 4) + 1 = 0 := rfl
  have h2 : (2 : Fin 4) + 1 = 3 := rfl
  have h1 : (1 : Fin 4) + 1 = 2 := rfl
  rw [zero_add, h1, h2, h3]
  ring

/-- The crossings lie in `k` pieces; so the boundaries of chains have dimension `n - k`. -/
theorem finrank_range_signedBoundary :
    finrank ℝ (LinearMap.range D.signedBoundary) + numClassesUnder D.edge D.turn =
      D.numCrossings := by
  classical
  let q : Fin D.numCrossings → Quotient D.pieceSetoid := fun c => Quotient.mk _ (c, 0)
  have hslot : ∀ x, Quotient.mk D.pieceSetoid x = q x.1 := by
    rintro ⟨c, s⟩
    have h : ∀ u, (Quotient.mk D.pieceSetoid (c, u)) = Quotient.mk D.pieceSetoid (c, u + 1) :=
      fun u => Quotient.sound (.rel _ _ (Or.inr rfl))
    fin_cases s
    exacts [rfl, (h 0).symm, ((h 0).trans (h 1)).symm, (((h 0).trans (h 1)).trans (h 2)).symm]
  let S : (Fin D.numCrossings → ℝ) →ₗ[ℝ] (Quotient D.pieceSetoid → ℝ) :=
    { toFun := fun h p => ∑ c, if q c = p then h c else 0
      map_add' := fun h h' => by
        ext p; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by split <;> simp
      map_smul' := fun a h => by ext p; simp [Finset.mul_sum] }
  have hsurj : Function.Surjective S := by
    intro g
    refine ⟨fun c => if (q c).out.1 = c then g (q c) else 0, funext fun p => ?_⟩
    have hp : q p.out.1 = p := (hslot p.out).symm.trans p.out_eq
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single p.out.1]
    · simp [hp]
    · intro c _ hc
      split_ifs with h1 h2
      · exact absurd h2 (fun h2 => hc (h2.symm.trans (by rw [h1])))
      · rfl
      · rfl
    · simp
  have hker : LinearMap.ker S = LinearMap.range D.signedBoundary := by
    refine le_antisymm ?_ ?_
    · intro h hh
      set W := LinearMap.range D.signedBoundary
      let e : Fin D.numCrossings → (Fin D.numCrossings → ℝ) ⧸ W := fun c =>
        Submodule.Quotient.mk (Pi.single c 1)
      have hconst : D.pieceSetoid ≤ Setoid.ker fun x => e x.1 := by
        refine Setoid.eqvGen_le ?_
        rintro x y (rfl | rfl)
        · let u : Fin D.numCrossings × Fin 4 → ℝ := Pi.single x 1 - Pi.single (D.edge x) 1
          have hu : u ∈ D.signedChains := fun y => by
            have h1 : D.edge y = x ↔ y = D.edge x :=
              ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [h, D.edge_edge]⟩
            simp [u, Pi.single_apply, h1]
          refine (Submodule.Quotient.eq W).2 ⟨⟨u, hu⟩, ?_⟩
          ext c
          have key : ∀ z : Fin D.numCrossings × Fin 4,
              ∑ s, (Pi.single z 1 : _ → ℝ) (c, s) = (Pi.single z.1 1 : _ → ℝ) c := by
            rintro ⟨a, b⟩
            simp [Pi.single_apply, ite_and]
          simp [signedBoundary, u, Finset.sum_sub_distrib, key]
        · rfl
      let ebar : Quotient D.pieceSetoid → (Fin D.numCrossings → ℝ) ⧸ W :=
        Quotient.lift (fun x => e x.1) fun _ _ h => hconst h
      have hsum : Submodule.Quotient.mk (p := W) h = ∑ p, S h p • ebar p := by
        have : (h : Fin D.numCrossings → ℝ) = ∑ c, h c • Pi.single c 1 := by
          funext j; simp [Pi.single_apply]
        conv_lhs => rw [this]
        change W.mkQ _ = _
        simp only [map_sum, map_smul, S, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [ite_smul, ebar, q, e]
      rw [hh] at hsum
      simpa [Submodule.Quotient.mk_eq_zero] using hsum
    · rintro _ ⟨⟨z, hz⟩, rfl⟩
      refine LinearMap.mem_ker.2 (funext fun p => ?_)
      simp only [S, signedBoundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      have hz' : (∑ c, if q c = p then ∑ s, z (c, s) else 0) =
          ∑ x : Fin D.numCrossings × Fin 4, if Quotient.mk D.pieceSetoid x = p then z x else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [hslot]
        split <;> simp
      rw [hz']
      have hinv : ∀ x, (Quotient.mk D.pieceSetoid (D.edge x)) = Quotient.mk D.pieceSetoid x :=
        fun x => Quotient.sound (.symm _ _ (.rel _ _ (Or.inl rfl)))
      refine Finset.sum_involution (fun x _ => D.edge x) (fun x _ => ?_)
        (fun x _ _ => D.edge_ne x) (fun x _ => Finset.mem_univ _) (fun x _ => D.edge_edge x)
      simp only [hinv, hz x]
      split <;> simp
  have h := LinearMap.finrank_range_add_finrank_ker S
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hker, finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rw [numClassesUnder_eq_card_quotient D.edge_injective D.turn_injective,
    show Nat.card (Quotient (generatedSetoid D.edge D.turn)) = Nat.card (Quotient D.pieceSetoid)
      from rfl]
  omega

theorem finrank_circulations :
    finrank ℝ D.circulations = D.numCrossings + numClassesUnder D.edge D.turn := by
  have h := LinearMap.finrank_range_add_finrank_ker D.signedBoundary
  rw [finrank_signedChains] at h
  have h' := D.finrank_range_signedBoundary
  have hmap : finrank ℝ D.circulations = finrank ℝ (LinearMap.ker D.signedBoundary) :=
    (Submodule.equivMapOfInjective _ D.signedChains.subtype_injective _).finrank_eq.symm
  omega

theorem finrank_range_faceDifference :
    finrank ℝ (LinearMap.range D.faceDifference) + numClassesUnder D.edge D.turn = D.numFaces := by
  classical
  have hφ : Function.Injective fun x => D.turn (D.edge x) :=
    D.turn_injective.comp D.edge_injective
  have hfp : D.faceSetoid ≤ D.pieceSetoid := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact .trans _ _ _ (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr rfl))
    · exact .refl _
  let P : (Quotient D.pieceSetoid → ℝ) →ₗ[ℝ] (Quotient D.faceSetoid → ℝ) :=
    LinearMap.funLeft ℝ ℝ (Quotient.map' id hfp)
  have hinj : Function.Injective P := LinearMap.funLeft_injective_of_surjective _ _ _
    fun p => Quotient.inductionOn' p fun x => ⟨Quotient.mk'' x, rfl⟩
  have hker : LinearMap.ker D.faceDifference = LinearMap.range P := by
    refine le_antisymm (fun f hf => ?_) ?_
    · have hedge : ∀ x, f (Quotient.mk'' (D.edge x)) = f (Quotient.mk'' x) := fun x =>
        sub_eq_zero.1 (congrFun hf x)
      have hpiece : D.pieceSetoid ≤ Setoid.ker fun x => f (Quotient.mk'' x) := by
        refine Setoid.eqvGen_le ?_
        rintro x y (rfl | rfl)
        · exact (hedge x).symm
        · refine (hedge x).symm.trans (congrArg f (Quotient.sound (.rel _ _ (Or.inl ?_))))
          simp [D.edge_edge]
      exact ⟨Quotient.lift (fun x => f (Quotient.mk'' x)) fun _ _ h => hpiece h,
        funext fun q => Quotient.inductionOn' q fun x => rfl⟩
    · rintro _ ⟨g, rfl⟩
      refine funext fun x => sub_eq_zero.2 ?_
      exact congrArg g (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (Or.inl rfl))))
  have h := LinearMap.finrank_range_add_finrank_ker D.faceDifference
  rw [hker, LinearMap.finrank_range_of_inj hinj, finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
  rw [numFaces, numClassesUnder_eq_card_quotient hφ Function.injective_id,
    numClassesUnder_eq_card_quotient D.edge_injective D.turn_injective]
  exact h

variable {D}

/-- A code is planar when every circulation has a potential: a function of the slots that is
constant round each face and grows across each edge by the flow along it. -/
theorem isPlanar_of_exists_potential
    (h : ∀ z : Fin D.numCrossings × Fin 4 → ℝ, (∀ x, z (D.edge x) = -z x) →
      (∀ c, ∑ s, z (c, s) = 0) → ∃ ψ : Fin D.numCrossings × Fin 4 → ℝ,
        (∀ x, ψ (D.turn (D.edge x)) = ψ x) ∧ ∀ x, ψ (D.edge x) - ψ x = z x) :
    D.IsPlanar := by
  have heq : LinearMap.range D.faceDifference = D.circulations := by
    refine le_antisymm (fun z ⟨f, hf⟩ => hf ▸ D.faceDifference_mem_circulations f) fun z hz => ?_
    obtain ⟨hz₁, hz₂⟩ := mem_circulations_iff.1 hz
    obtain ⟨ψ, hψ₁, hψ₂⟩ := h z hz₁ hz₂
    have hconst : D.faceSetoid ≤ Setoid.ker ψ := by
      refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl)
      · exact (hψ₁ x).symm
      · rfl
    exact ⟨Quotient.lift ψ fun _ _ h => hconst h, funext hψ₂⟩
  have h1 := D.finrank_range_faceDifference
  rw [heq, D.finrank_circulations] at h1
  simp only [IsPlanar]
  omega

end Canon.UnorientedDiagram
