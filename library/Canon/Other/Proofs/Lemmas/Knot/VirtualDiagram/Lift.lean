import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Cover
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Passes

/-!
# Lifts of diagrams and the orbits of a first one

Given an element over each point, the lift of a diagram keeps the crossings whose two visits lie
over one element. The labels and a first diagram give a set of orbits with an element over each
point; every diagram lifted to it has at most the complexity of the first one, as soon as one
pairing fits both.
-/

noncomputable section

open Function

namespace Canon.PairedPoints

variable {P : Type*} (G : PairedPoints P) (τ : Equiv.Perm P) {Ω : Type*}

open Classical in
/-- The diagram that keeps the crossings whose two visits lie over one element. -/
def liftKeep (w : P → Ω) : PairedPoints P :=
  G.keep (fun p => w (G.mate p) = w p) fun p => by rw [G.mate_mate]; exact eq_comm

lemma liftKeep_mate_of_eq {w : P → Ω} {p : P} (h : w (G.mate p) = w p) :
    (G.liftKeep w).mate p = G.mate p := by
  classical
  exact if_pos h

lemma liftKeep_mate_of_ne {w : P → Ω} {p : P} (h : w (G.mate p) ≠ w p) :
    (G.liftKeep w).mate p = p := by
  classical
  exact if_neg h

lemma liftKeep_congr {Ω' : Type*} {w : P → Ω} {w' : P → Ω'}
    (h : ∀ p, w (G.mate p) = w p ↔ w' (G.mate p) = w' p) : G.liftKeep w = G.liftKeep w' := by
  classical
  ext p : 2
  · exact if_congr (h p) rfl rfl
  · rfl
  · rfl

variable {Γ : Type*} [Group Γ] [MulAction Γ Ω] {ℓ : P → Γ}

/-- A diagram lifted along elements that the labels move along the circles maps to the covering. -/
lemma embeds_liftKeep {w : P → Ω} (hw : ∀ p, w (τ p) = ℓ p • w p) :
    (G.cover Ω).Embeds (coverNext τ ℓ Ω) (G.liftKeep w) τ fun p => (p, w p) where
  injective _ _ e := congrArg Prod.fst e
  map_next p := by simp [hw]
  map_flips _ := rfl
  map_mate p := by
    by_cases h : w (G.mate p) = w p
    · refine Or.inl ?_
      rw [G.liftKeep_mate_of_eq h, cover_mate, h]
    · refine Or.inr ⟨G.liftKeep_mate_of_ne h, ?_⟩
      rintro ⟨q, e⟩
      simp only [cover_mate, Prod.mk.injEq] at e
      exact h (by rw [← e.1, e.2])

section Orbits

variable (ℓ) (γ₀ : P → Γ) (w : P → Ω)

/-- The relations among the elements over the points that a diagram and a gauge impose. -/
inductive OrbitRel : Γ × P → Γ × P → Prop
  | next (γ : Γ) (p : P) : OrbitRel (γ, τ p) (γ * ℓ p, p)
  | mate (γ : Γ) (p : P) (h : γ₀ (G.mate p) • w (G.mate p) = γ₀ p • w p) :
      OrbitRel (γ * γ₀ (G.mate p), G.mate p) (γ * γ₀ p, p)

/-- The orbits of a diagram with labels. -/
def Orbit : Type _ := Quot (G.OrbitRel τ ℓ γ₀ w)

instance : MulAction Γ (G.Orbit τ ℓ γ₀ w) where
  smul δ := Quot.map (fun x => (δ * x.1, x.2)) fun _ _ h => by
    cases h with
    | next γ p => rw [← mul_assoc]; exact .next _ _
    | mate γ p h => simp only [← mul_assoc]; exact .mate _ _ h
  one_smul x := Quot.inductionOn x fun a => congrArg (Quot.mk _) (Prod.ext (one_mul _) rfl)
  mul_smul δ δ' x :=
    Quot.inductionOn x fun a => congrArg (Quot.mk _) (Prod.ext (mul_assoc _ _ _) rfl)

/-- The element over a point. -/
def orbitPoint (p : P) : G.Orbit τ ℓ γ₀ w := Quot.mk _ (1, p)

lemma smul_orbitPoint (γ : Γ) (p : P) :
    γ • G.orbitPoint τ ℓ γ₀ w p = Quot.mk _ (γ, p) :=
  congrArg (Quot.mk _) (Prod.ext (mul_one _) rfl)

lemma orbitPoint_next (p : P) :
    G.orbitPoint τ ℓ γ₀ w (τ p) = ℓ p • G.orbitPoint τ ℓ γ₀ w p := by
  rw [smul_orbitPoint]
  exact Quot.sound (by simpa using OrbitRel.next (G := G) (τ := τ) (ℓ := ℓ) (γ₀ := γ₀) (w := w) 1 p)

lemma orbitPoint_mate {p : P} (h : γ₀ (G.mate p) • w (G.mate p) = γ₀ p • w p) :
    γ₀ (G.mate p) • G.orbitPoint τ ℓ γ₀ w (G.mate p) = γ₀ p • G.orbitPoint τ ℓ γ₀ w p := by
  rw [smul_orbitPoint, smul_orbitPoint]
  exact Quot.sound (by simpa using OrbitRel.mate (G := G) (τ := τ) (ℓ := ℓ) 1 p h)

variable {ℓ γ₀ w}

/-- The orbits map onto the elements they were made from. -/
lemma exists_orbit_map (hw : ∀ p, w (τ p) = ℓ p • w p) :
    ∃ f : G.Orbit τ ℓ γ₀ w → Ω,
      ∀ (γ : Γ) p, f (γ • G.orbitPoint τ ℓ γ₀ w p) = γ • w p := by
  refine ⟨Quot.lift (fun x : Γ × P => x.1 • w x.2) fun a b h => ?_,
    fun γ p => by rw [smul_orbitPoint]⟩
  cases h with
  | next γ p => simp [hw, mul_smul]
  | mate γ p h => simp [mul_smul, h]

/-- A crossing kept by the orbits is kept by the elements they were made from. -/
lemma eq_of_orbit_eq (hw : ∀ p, w (τ p) = ℓ p • w p) {γ : P → Γ} {p q : P}
    (h : γ p • G.orbitPoint τ ℓ γ₀ w p = γ q • G.orbitPoint τ ℓ γ₀ w q) :
    γ p • w p = γ q • w q := by
  obtain ⟨f, hf⟩ := G.exists_orbit_map τ (γ₀ := γ₀) hw
  rw [← hf, h, hf]

/-- Lifting the first diagram to the orbits keeps its crossings. -/
lemma liftKeep_orbit_self (hw : ∀ p, w (τ p) = ℓ p • w p) :
    G.liftKeep (fun p => γ₀ p • G.orbitPoint τ ℓ γ₀ w p) = G.liftKeep fun p => γ₀ p • w p :=
  G.liftKeep_congr fun _ => ⟨G.eq_of_orbit_eq τ hw, G.orbitPoint_mate τ ℓ γ₀ w⟩

/-- A diagram lifted to the orbits of a first one has at most its complexity, when one pairing
fits both. -/
theorem complexity_liftKeep_le [Finite P] (G' : PairedPoints P) {γ : P → Γ} {A : Type*}
    [AddCommGroup A] [Module ℚ A] {Φ : Γ → G.Orbit τ ℓ γ₀ w → A} {B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ}
    (hΦ : IsActionCocycle Φ) (h₀ : G.Fits τ (gaugeLabel τ ℓ γ₀) Φ B)
    (h : G'.Fits τ (gaugeLabel τ ℓ γ) Φ B) :
    (G'.liftKeep fun p => γ p • G.orbitPoint τ ℓ γ₀ w p).complexity τ ≤
      (G.liftKeep fun p => γ₀ p • G.orbitPoint τ ℓ γ₀ w p).complexity τ := by
  classical
  set o := G.orbitPoint τ ℓ γ₀ w
  set K₀ := G.liftKeep fun p => γ₀ p • o p with hK₀
  set K := G'.liftKeep fun p => γ p • o p with hK
  have ho : ∀ (β : P → Γ) p, β (τ p) • o (τ p) = gaugeLabel τ ℓ β p • β p • o p := fun β p => by
    simp only [o]
    rw [G.orbitPoint_next τ ℓ γ₀ w p, smul_smul, smul_smul, gaugeLabel, inv_mul_cancel_right]
  let val : (P → Γ) → (P →₀ ℚ) →ₗ[ℚ] A := fun β =>
    coverValue (gaugeLabel τ ℓ β) Φ ∘ₗ Finsupp.lmapDomain ℚ ℚ fun p => (p, β p • o p)
  have hval : ∀ β p, val β (Finsupp.single p 1) =
      Φ (β (τ p)) (o (τ p)) + Φ (ℓ p) (o p) - Φ (β p) (o p) := fun β p => by
    simp only [val, LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      coverValue_single, one_smul, gaugeLabel]
    rw [hΦ (β (τ p) * ℓ p), hΦ (β (τ p)), hΦ.inv, inv_smul_smul,
      ← G.orbitPoint_next τ ℓ γ₀ w p]
    abel
  have e₀ := G.embeds_liftKeep τ (ℓ := gaugeLabel τ ℓ γ₀) (w := fun p => γ₀ p • o p) (ho γ₀)
  have e := G'.embeds_liftKeep τ (ℓ := gaugeLabel τ ℓ γ) (w := fun p => γ p • o p) (ho γ)
  set Λ := LinearMap.range (val γ₀ ∘ₗ (K₀.cycles τ).subtype)
  obtain ⟨H, hH, hL⟩ := K₀.exists_potential_of_vanishing τ (Λ.mkQ ∘ₗ val γ₀) fun c hc =>
    (Submodule.Quotient.mk_eq_zero Λ).2 ⟨⟨c, hc⟩, rfl⟩
  simp only [LinearMap.comp_apply, hval, Submodule.mkQ_apply, Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_add] at hL
  let π : P → A ⧸ Λ := fun p => -H p - Submodule.Quotient.mk (Φ (γ₀ p) (o p))
  have hπ : ∀ p, (Submodule.Quotient.mk (Φ (ℓ p) (o p)) : A ⧸ Λ) = π (τ p) - π p := fun p => by
    have := hL p
    simp only [π]
    rw [← sub_eq_zero] at this ⊢
    rw [← this]
    abel
  let F : G.Orbit τ ℓ γ₀ w → A ⧸ Λ :=
    Quot.lift (fun x => Submodule.Quotient.mk (Φ x.1 (o x.2)) + π x.2) fun a b hab => by
      cases hab with
      | next δ p =>
        simp only [hΦ δ, ← G.orbitPoint_next τ ℓ γ₀ w p, o, Submodule.Quotient.mk_add]
        rw [show (Submodule.Quotient.mk (Φ (ℓ p) (G.orbitPoint τ ℓ γ₀ w p)) : A ⧸ Λ) = _ from hπ p]
        abel
      | mate δ p hp =>
        have hq : γ₀ (G.mate p) • o (G.mate p) = γ₀ p • o p := G.orbitPoint_mate τ ℓ γ₀ w hp
        have hm : K₀.mate p = G.mate p := G.liftKeep_mate_of_eq hq
        simp only [hΦ δ, hq, π, Submodule.Quotient.mk_add]
        rw [← hm, hH, hm]
        abel
  have hF : ∀ δ p, F (δ • o p) = Submodule.Quotient.mk (Φ δ (o p)) + π p := fun δ p => by
    rw [smul_orbitPoint]
  have hrange : LinearMap.range (val γ ∘ₗ (K.cycles τ).subtype) ≤ Λ := by
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero Λ).1 ?_
    refine K.vanishing_of_potential τ (Λ.mkQ ∘ₗ val γ) (fun p => -F (γ p • o p)) (fun p => ?_)
      (fun p => ?_) hc
    · show -F (γ (K.mate p) • o (K.mate p)) = -F (γ p • o p)
      by_cases hp : γ (G'.mate p) • o (G'.mate p) = γ p • o p
      · rw [G'.liftKeep_mate_of_eq hp, hp]
      · rw [G'.liftKeep_mate_of_ne hp]
    · simp only [LinearMap.comp_apply, hval, hF, Submodule.mkQ_apply, Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_add, hπ]
      abel
  refine complexity_le_of_le ?_ (numPieces_le_of_le ?_)
  · refine finrank_range_le_of_factor B (K.cycleForm τ) (K₀.cycleForm τ)
      (val γ ∘ₗ (K.cycles τ).subtype) (val γ₀ ∘ₗ (K₀.cycles τ).subtype) (fun a b => ?_)
      (fun a b => ?_) hrange
    · exact (e.inter_map a.2 b.2).symm.trans
        (h _ (e.map_mem_cycles a.2) _ (e.map_mem_cycles b.2))
    · exact (e₀.inter_map a.2 b.2).symm.trans
        (h₀ _ (e₀.map_mem_cycles a.2) _ (e₀.map_mem_cycles b.2))
  · let cl : G.Orbit τ ℓ γ₀ w → Quotient (K₀.pieceSetoid τ) :=
      Quot.lift (fun x => Quotient.mk _ x.2) fun a b hab => by
        cases hab with
        | next δ p =>
          exact Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
        | mate δ p hp =>
          exact Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _
            (Or.inr (G.liftKeep_mate_of_eq (G.orbitPoint_mate τ ℓ γ₀ w hp)))))
    refine pieceSetoid_le _ τ (fun p => Relation.EqvGen.rel _ _ (Or.inl rfl)) fun p => ?_
    by_cases hp : γ (G'.mate p) • o (G'.mate p) = γ p • o p
    · rw [G'.liftKeep_mate_of_eq hp]
      have := congrArg cl hp
      rw [smul_orbitPoint, smul_orbitPoint] at this
      exact Setoid.symm' _ (Quotient.exact this)
    · rw [G'.liftKeep_mate_of_ne hp]

end Orbits

end Canon.PairedPoints
