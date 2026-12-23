/-
Finitely many incidences of translates of a ball and of peripheral sets determine an action.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.GluedCover
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Tactic.Group

/-!
# Covering data of an isometric action

A group acts by isometries on a simply connected space.  Given are a ball, finitely many
peripheral open sets, each with a subgroup that keeps it, and the lists of group elements and
cosets that are allowed to bring a ball or a peripheral set to meet the ball.  If the lists are
closed under the products that matter, are big enough to cover the ball with room and link the
translates, then they are complete: every translate that meets is listed.  Hence proper
discontinuity, faithfulness and the shape of a fundamental domain follow from checks about the
listed elements alone (Poincaré, Macbeath).

## Main results

* `LowDimensionalTopology.IsCoveringData.mem_of_meet`: the list of translates of the ball is complete.
* `LowDimensionalTopology.IsCoveringData.eq_of_meet`: peripheral sets whose translates meet are equal.
* `LowDimensionalTopology.IsCoveringData.exists_mem_or_mem`: the translates cover the space.
-/

open Set Metric Pointwise Topology

namespace LowDimensionalTopology

variable {G X J : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- The checks on the data `o`, `R`, `r`, `H`, `P`, `E`, `F`: `E` lists the elements that may move
the ball about `o` of radius `R` onto one meeting it, and `F j` the cosets of `P j` whose
translate of `H j` may meet it. -/
structure IsCoveringData (o : X) (R r : ℝ) (H : J → Set X) (P : J → Subgroup G) (E : Set G)
    (F : (j : J) → Set (G ⧸ P j)) : Prop where
  /-- The room is positive. -/
  pos : 0 < r
  /-- The radius is positive. -/
  radius_pos : 0 < R
  /-- The ball is preconnected. -/
  isPreconnected_ball : IsPreconnected (ball o R)
  /-- The peripheral sets are open. -/
  isOpen : ∀ j, IsOpen (H j)
  /-- The peripheral sets are preconnected. -/
  isPreconnected : ∀ j, IsPreconnected (H j)
  /-- Each subgroup keeps its set. -/
  smul_eq : ∀ j, ∀ p ∈ P j, p • H j = H j
  /-- The identity is listed. -/
  one_mem : (1 : G) ∈ E
  /-- The list is symmetric. -/
  inv_mem : ∀ u ∈ E, u⁻¹ ∈ E
  /-- Products of listed elements are listed where three balls meet. -/
  mul_mem : ∀ u ∈ E, ∀ v ∈ E, (ball o R ∩ u • ball o R ∩ (u * v) • ball o R).Nonempty → u * v ∈ E
  /-- Listed elements carry listed cosets to listed ones where two balls and a set meet. -/
  mul_coset_mem : ∀ j, ∀ u ∈ E, ∀ f : G, (f : G ⧸ P j) ∈ F j →
    (ball o R ∩ u • ball o R ∩ (u * f) • H j).Nonempty → ((u * f : G) : G ⧸ P j) ∈ F j
  /-- Two listed translates of the balls at one peripheral set that meet are listed. -/
  mul_inv_mem : ∀ j, ∀ f f' : G, (f : G ⧸ P j) ∈ F j → (f' : G ⧸ P j) ∈ F j →
    (ball o R ∩ (f * f'⁻¹) • ball o R ∩ f • H j).Nonempty → f * f'⁻¹ ∈ E
  /-- Listed peripheral sets do not meet in the ball. -/
  eq_of_inter : ∀ i j, ∀ f f' : G, (f : G ⧸ P i) ∈ F i → (f' : G ⧸ P j) ∈ F j →
    (ball o R ∩ f • H i ∩ f' • H j).Nonempty → i = j ∧ f⁻¹ * f' ∈ P j
  /-- Each point of the ball is deep in a listed ball or a listed peripheral set. -/
  room_ball : ∀ x ∈ ball o R, (∃ u ∈ E, dist x (u • o) + r ≤ R) ∨
    ∃ j, ∃ f : G, (f : G ⧸ P j) ∈ F j ∧ ball x r ⊆ f • H j
  /-- Each point of a peripheral set is deep in it or in a ball to which it is listed. -/
  room_set : ∀ j, ∀ x ∈ H j, ball x r ⊆ H j ∨
    ∃ g : G, ((g⁻¹ : G) : G ⧸ P j) ∈ F j ∧ dist x (g • o) + r ≤ R
  /-- Each peripheral set has a listed translate that meets the ball. -/
  exists_coset : ∀ j, ∃ f : G, (f : G ⧸ P j) ∈ F j ∧ (ball o R ∩ f • H j).Nonempty
  /-- The listed elements whose translates meet generate. -/
  closure_eq_top : Subgroup.closure {u | u ∈ E ∧ (ball o R ∩ u • ball o R).Nonempty} = ⊤

namespace IsCoveringData

variable {o : X} {R r : ℝ} {H : J → Set X} {P : J → Subgroup G} {E : Set G}
  {F : (j : J) → Set (G ⧸ P j)} (h : IsCoveringData o R r H P E F)

/-- The translates of the ball and of the peripheral sets. -/
def piece (o : X) (R : ℝ) (H : J → Set X) (P : J → Subgroup G) :
    G ⊕ (Σ j, G ⧸ P j) → Set X
  | .inl g => g • ball o R
  | .inr a => a.2.out • H a.1

/-- The listed incidences of the translates. -/
def incident (P : J → Subgroup G) (E : Set G) (F : (j : J) → Set (G ⧸ P j)) :
    G ⊕ (Σ j, G ⧸ P j) → G ⊕ (Σ j, G ⧸ P j) → Prop
  | .inl g, .inl g' => g⁻¹ * g' ∈ E
  | .inl g, .inr a => g⁻¹ • a.2 ∈ F a.1
  | .inr a, .inl g => g⁻¹ • a.2 ∈ F a.1
  | .inr a, .inr b => a = b

omit [IsIsometricSMul G X] in
include h in
/-- The translate of a peripheral set by any representative of a coset. -/
theorem out_smul_eq (j : J) (g : G) : (g : G ⧸ P j).out • H j = g • H j := by
  obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul (P j) g
  rw [hp, mul_smul, h.smul_eq j p p.2]

omit [IsIsometricSMul G X] in
theorem smul_piece_inl (a g : G) : a • piece o R H P (.inl g) = piece o R H P (.inl (a * g)) :=
  (mul_smul a g _).symm

omit [IsIsometricSMul G X] in
include h in
theorem smul_piece_inr (a : G) (b : Σ j, G ⧸ P j) :
    a • piece o R H P (.inr b) = piece o R H P (.inr ⟨b.1, a • b.2⟩) := by
  obtain ⟨j, q⟩ := b
  induction q using QuotientGroup.induction_on with
  | H f =>
    show a • ((f : G ⧸ P j).out • H j) = (a • (f : G ⧸ P j)).out • H j
    rw [MulAction.Quotient.smul_coe, h.out_smul_eq, h.out_smul_eq, smul_eq_mul, mul_smul]

omit [PseudoMetricSpace X] [IsIsometricSMul G X] in
theorem smul_mem_inter {a : G} {x : X} {A B C : Set X} (hA : x ∈ A) (hB : x ∈ B) (hC : x ∈ C) :
    (a • A ∩ a • B ∩ a • C).Nonempty :=
  ⟨a • x, ⟨⟨smul_mem_smul_set hA, smul_mem_smul_set hB⟩, smul_mem_smul_set hC⟩⟩

theorem incident_symm (hinv : ∀ u ∈ E, u⁻¹ ∈ E) : ∀ a b : G ⊕ (Σ j, G ⧸ P j),
    incident P E F a b → incident P E F b a
  | .inl g, .inl g', hab => by simpa [incident, mul_inv_rev] using hinv _ hab
  | .inl _, .inr _, hab => hab
  | .inr _, .inl _, hab => hab
  | .inr _, .inr _, hab => Eq.symm hab

include h in
theorem incident_trans_ball_ball_set {g g' : G} {b : Σ j, G ⧸ P j} {x : X}
    (hx : x ∈ g • ball o R) (hx' : x ∈ g' • ball o R) (hb : x ∈ piece o R H P (.inr b))
    (h1 : g⁻¹ * g' ∈ E) (h2 : g'⁻¹ • b.2 ∈ F b.1) : g⁻¹ • b.2 ∈ F b.1 := by
  obtain ⟨j, q⟩ := b
  induction q using QuotientGroup.induction_on with
  | H f =>
    have e : (g⁻¹ * g') * (g'⁻¹ * f) = g⁻¹ * f := by group
    have hx3 : x ∈ f • H j := by simpa [piece, h.out_smul_eq] using hb
    obtain ⟨y, hy⟩ := smul_mem_inter (a := g⁻¹) hx hx' hx3
    have := h.mul_coset_mem j _ h1 (g'⁻¹ * f) h2 ⟨y, by simpa [smul_smul, e] using hy⟩
    simpa [e] using this

include h in
/-- The translates form a gluing family. -/
theorem isGluingFamily : IsGluingFamily (piece o R H P) (incident P E F) r where
  isOpen := by
    rintro (g | a)
    · exact isOpen_ball.smul g
    · exact (h.isOpen _).smul _
  isPreconnected := by
    rintro (g | a)
    · exact h.isPreconnected_ball.image _ (continuous_const_smul g).continuousOn
    · exact (h.isPreconnected _).image _ (continuous_const_smul a.2.out).continuousOn
  refl := by
    rintro (g | a) -
    · simpa [incident] using h.one_mem
    · rfl
  symm := incident_symm h.inv_mem
  trans := by
    rintro (g | a) (g' | b) (g'' | c) x hx hx' hx'' h1 h2
    · have e : (g⁻¹ * g') * (g'⁻¹ * g'') = g⁻¹ * g'' := by group
      obtain ⟨y, hy⟩ := smul_mem_inter (a := g⁻¹) hx hx' hx''
      have := h.mul_mem _ h1 _ h2 ⟨y, by simpa [piece, smul_smul, e] using hy⟩
      rwa [e] at this
    · exact h.incident_trans_ball_ball_set hx hx' hx'' h1 h2
    · obtain ⟨j, q⟩ := b
      induction q using QuotientGroup.induction_on with
      | H f =>
        have e : (g⁻¹ * f) * (g''⁻¹ * f)⁻¹ = g⁻¹ * g'' := by group
        have hx2 : x ∈ f • H j := by simpa [piece, h.out_smul_eq] using hx'
        obtain ⟨y, hy⟩ := smul_mem_inter (a := g⁻¹) hx hx'' hx2
        have := h.mul_inv_mem j (g⁻¹ * f) (g''⁻¹ * f) h1 h2
          ⟨y, by simpa [piece, smul_smul, e] using hy⟩
        rwa [e] at this
    · subst h2
      exact h1
    · exact h.incident_trans_ball_ball_set hx'' hx' hx
        (by simpa [incident, mul_inv_rev] using h.inv_mem _ h2) h1
    · obtain ⟨i, q⟩ := a
      obtain ⟨j, q'⟩ := c
      induction q using QuotientGroup.induction_on with
      | H f =>
        induction q' using QuotientGroup.induction_on with
        | H f' =>
          have hxa : x ∈ f • H i := by simpa [piece, h.out_smul_eq] using hx
          have hxc : x ∈ f' • H j := by simpa [piece, h.out_smul_eq] using hx''
          obtain ⟨y, hy⟩ := smul_mem_inter (a := g'⁻¹) hx' hxa hxc
          obtain ⟨rfl, hmem⟩ := h.eq_of_inter _ _ _ _ h1 h2
            ⟨y, by simpa [piece, smul_smul] using hy⟩
          show (⟨i, (f : G ⧸ P i)⟩ : Σ j, G ⧸ P j) = ⟨i, (f' : G ⧸ P i)⟩
          rw [QuotientGroup.eq.2 (show f⁻¹ * f' ∈ P i by simpa [mul_assoc] using hmem)]
    · subst h1
      exact h2
    · subst h1
      exact h2
  pos := h.pos
  room := by
    rintro (g | a) x hx
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨u, hu, hd⟩ | ⟨j, f, hf, hb⟩ := h.room_ball y hy
      · refine ⟨.inl (g * u), by simpa [incident] using hu, ?_⟩
        rw [← smul_piece_inl, ← smul_ball]
        refine smul_set_mono ?_
        rw [piece, smul_ball]
        exact ball_subset_ball' (by linarith)
      · refine ⟨.inr ⟨j, g • (f : G ⧸ P j)⟩, by simpa [incident] using hf, ?_⟩
        rw [← h.smul_piece_inr g ⟨j, (f : G ⧸ P j)⟩, ← smul_ball]
        exact smul_set_mono (by rwa [piece, h.out_smul_eq])
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain hb | ⟨g, hg, hd⟩ := h.room_set a.1 y hy
      · refine ⟨.inr a, rfl, ?_⟩
        rw [← smul_ball]
        exact smul_set_mono hb
      · refine ⟨.inl (a.2.out * g), ?_, ?_⟩
        · have e : (a.2.out * g)⁻¹ * a.2.out = g⁻¹ := by group
          have e' : (a.2.out * g)⁻¹ • a.2 = ((g⁻¹ : G) : G ⧸ P a.1) := by
            calc (a.2.out * g)⁻¹ • a.2 = (a.2.out * g)⁻¹ • ((a.2.out : G) : G ⧸ P a.1) := by
                  rw [QuotientGroup.out_eq']
              _ = _ := by rw [MulAction.Quotient.smul_coe, smul_eq_mul, e]
          show (a.2.out * g)⁻¹ • a.2 ∈ F a.1
          rwa [e']
        · rw [← smul_piece_inl, ← smul_ball]
          refine smul_set_mono ?_
          rw [piece, smul_ball]
          exact ball_subset_ball' (by linarith)
  linked := by
    set r' := fun a b : G ⊕ (Σ j, G ⧸ P j) =>
      incident P E F a b ∧ (piece o R H P a ∩ piece o R H P b).Nonempty with hr'
    have hsymm : Std.Symm r' := ⟨fun a b hab =>
      ⟨incident_symm h.inv_mem _ _ hab.1, by rw [inter_comm]; exact hab.2⟩⟩
    have hball : ∀ g : G, Relation.ReflTransGen r' (.inl 1) (.inl g) := fun g => by
      suffices ∀ a : G, Relation.ReflTransGen r' (.inl a) (.inl (a * g)) by simpa using this 1
      have hg : g ∈ Subgroup.closure {u | u ∈ E ∧ (ball o R ∩ u • ball o R).Nonempty} :=
        h.closure_eq_top ▸ Subgroup.mem_top g
      induction hg using Subgroup.closure_induction with
      | mem u hu =>
        intro a
        obtain ⟨y, hy, hy'⟩ := hu.2
        refine .single ⟨by simpa [incident] using hu.1, a • y, smul_mem_smul_set hy, ?_⟩
        rw [← smul_piece_inl]
        exact smul_mem_smul_set hy'
      | one => simp [Relation.ReflTransGen.refl]
      | mul u v _ _ hu hv => exact fun a => (hu a).trans (by simpa [mul_assoc] using hv (a * u))
      | inv u _ hu => exact fun a => (by simpa using symm (hu (a * u⁻¹)))
    have hall : ∀ a, Relation.ReflTransGen r' (.inl 1) a := by
      rintro (g | ⟨j, q⟩)
      · exact hball g
      · obtain ⟨f, hf, y, hy, hy'⟩ := h.exists_coset j
        induction q using QuotientGroup.induction_on with
        | H g =>
          refine (hball (g * f⁻¹)).trans (.single ⟨?_, (g * f⁻¹) • y, smul_mem_smul_set hy, ?_⟩)
          · simpa [incident] using hf
          · show (g * f⁻¹) • y ∈ (g : G ⧸ P j).out • H j
            rw [h.out_smul_eq]
            have := smul_mem_smul_set (a := g * f⁻¹) hy'
            rwa [smul_smul, inv_mul_cancel_right] at this
    exact fun a b => (symm (hall a)).trans (hall b)

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

include h in
/-- An element that brings the ball to meet itself is listed. -/
theorem mem_of_meet {g : G} (hg : (ball o R ∩ g • ball o R).Nonempty) : g ∈ E := by
  obtain ⟨x, hx, hxg⟩ := hg
  simpa [incident] using h.isGluingFamily.near_of_mem (i := .inl 1) (j := .inl g)
    (by simpa [piece] using hx) hxg

include h in
/-- Peripheral sets whose translates meet are equal. -/
theorem eq_of_meet {i j : J} {g : G} (hg : (H i ∩ g • H j).Nonempty) : i = j ∧ g ∈ P j := by
  obtain ⟨x, hx, hxg⟩ := hg
  have hab : (⟨i, ((1 : G) : G ⧸ P i)⟩ : Σ j, G ⧸ P j) = ⟨j, (g : G ⧸ P j)⟩ :=
    h.isGluingFamily.near_of_mem (i := .inr _) (j := .inr _) (x := x)
      (by simpa [piece, h.out_smul_eq] using hx) (by simpa [piece, h.out_smul_eq] using hxg)
  obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.1 hab
  exact ⟨rfl, by simpa using QuotientGroup.eq.1 (eq_of_heq hq)⟩

include h in
/-- The translates cover the space. -/
theorem exists_mem_or_mem (x : X) : (∃ g : G, dist x (g • o) < R) ∨ ∃ j, ∃ g : G, x ∈ g • H j := by
  obtain ⟨g | ⟨j, q⟩, hx⟩ := h.isGluingFamily.exists_mem (.inl 1)
    ⟨o, by simpa [piece] using h.radius_pos⟩ x
  · exact .inl ⟨g, by simpa [piece, smul_ball] using hx⟩
  · exact .inr ⟨j, q.out, hx⟩

end IsCoveringData

end LowDimensionalTopology
