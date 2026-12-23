/-
Tests for regluing along a splitting surface.
-/
import Canon.Manifold3.Regluing
import Canon.Lemmas.Manifold3.RegluingPieces
import Canon.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardSphere
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for `Manifold3.IsRegluing`

* Regluing by the identity gives back the space, and a Heegaard splitting of the 3-sphere so
  gives the 3-sphere; the result is unique up to homeomorphism.
* For closed pieces and a homeomorphism of their intersection a regluing is the same as two
  closed subspaces which meet exactly along the glued intersection; so every homeomorphism of a
  Heegaard surface has a compact one; a circle cut into two arcs and reglued by the exchange of
  their endpoints is a circle.  Two open pieces which cover a space give it back.
* Non-examples: the result has no further point, points are identified only along the splitting
  and only with their images, the pieces keep their topology, and the direction of the map
  matters: two segments, each hanging
  at one of three points that a cyclic permutation moves, are joined into one segment in one
  direction only.
-/

namespace Manifold3.RegluingSanity

open Set Topology

variable {M : Type*} [TopologicalSpace M] {H₁ H₂ : Set M}

/-- Regluing by the identity gives back the space. -/
theorem isRegluing_id (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (hu : H₁ ∪ H₂ = univ) :
    IsRegluing H₁ H₂ id M := by
  refine .of_isClosedEmbedding (j₁ := Subtype.val) (j₂ := Subtype.val)
    h₁.isClosedEmbedding_subtypeVal h₂.isClosedEmbedding_subtypeVal (by simpa using hu) ?_
    fun _ => rfl
  rw [Subtype.range_coe, Subtype.range_coe]
  ext x
  simp [and_comm]

/-- The 3-sphere, cut along any Heegaard surface and reglued by the identity, is the 3-sphere. -/
theorem exists_isRegluing_sphere (g : ℕ) :
    ∃ H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsHeegaardSplitting g H₁ H₂ ∧
        IsRegluing H₁ H₂ id (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨H₁, H₂, h⟩ := exists_isHeegaardSplitting_sphere g
  exact ⟨H₁, H₂, h, isRegluing_id h.isCompact_fst.isClosed h.isCompact_snd.isClosed
    h.union_eq_univ⟩

/-- Two open pieces which cover a space, reglued by the identity, give it back. -/
theorem isRegluing_id_of_isOpen (h₁ : IsOpen H₁) (h₂ : IsOpen H₂) (hu : H₁ ∪ H₂ = univ) :
    IsRegluing H₁ H₂ id M := by
  let r : ↥H₁ ⊕ ↥H₂ → ↥H₁ ⊕ ↥H₂ → Prop := fun a b =>
    ∃ x : ↥(H₁ ∩ H₂), a = Sum.inl ⟨x, x.2.1⟩ ∧ b = Sum.inr ⟨x, x.2.2⟩
  let Φ : Quot r → M := Quot.lift (Sum.elim Subtype.val Subtype.val) (by
    rintro _ _ ⟨x, rfl, rfl⟩
    rfl)
  have hinj : Function.Injective Φ := by
    rintro ⟨a | a⟩ ⟨b | b⟩ h
    · exact congrArg (fun x => Quot.mk r (Sum.inl x)) (Subtype.ext h)
    · exact Quot.sound ⟨⟨a, a.2, (show (a : M) = b from h) ▸ b.2⟩, rfl,
        congrArg Sum.inr (Subtype.ext h.symm)⟩
    · exact (Quot.sound ⟨⟨b, b.2, (show (b : M) = a from h.symm) ▸ a.2⟩, rfl,
        congrArg Sum.inr (Subtype.ext h)⟩).symm
    · exact congrArg (fun x => Quot.mk r (Sum.inr x)) (Subtype.ext h)
  have hsurj : Function.Surjective Φ := fun p => by
    rcases (hu ▸ mem_univ p : p ∈ H₁ ∪ H₂) with h | h
    exacts [⟨Quot.mk r (Sum.inl ⟨p, h⟩), rfl⟩, ⟨Quot.mk r (Sum.inr ⟨p, h⟩), rfl⟩]
  have hopen : IsOpenMap Φ := fun U hU => by
    have e : Φ '' U = Sum.elim (Subtype.val : H₁ → M) (Subtype.val : H₂ → M) ''
        (Quot.mk r ⁻¹' U) := by
      ext p
      exact ⟨fun ⟨q, hq, h⟩ => by
          obtain ⟨a, rfl⟩ := Quot.exists_rep q
          exact ⟨a, hq, h⟩,
        fun ⟨a, ha, h⟩ => ⟨_, ha, h⟩⟩
    rw [e]
    exact (h₁.isOpenMap_subtype_val.sumElim h₂.isOpenMap_subtype_val) _
      (hU.preimage continuous_quot_mk)
  exact ⟨((Equiv.ofBijective Φ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    (continuous_quot_lift _ (continuous_subtype_val.sumElim continuous_subtype_val)) hopen).symm⟩

/-- The line, cut into two overlapping open half-lines, is reglued by the identity to the line. -/
theorem isRegluing_open_halfLines : IsRegluing (Iio (1 : ℝ)) (Ioi 0) id ℝ :=
  isRegluing_id_of_isOpen isOpen_Iio isOpen_Ioi (eq_univ_of_forall fun x => by
    rcases lt_or_ge x 1 with h | h
    exacts [Or.inl h, Or.inr (lt_of_lt_of_le one_pos h)])

/-- A homeomorphic image of a regluing is one. -/
theorem isRegluing_of_homeomorph {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {N N' : Type*}
    [TopologicalSpace N] [TopologicalSpace N'] (h : IsRegluing H₁ H₂ ψ N) (f : N ≃ₜ N') :
    IsRegluing H₁ H₂ ψ N' :=
  h.map f.symm.trans

/-- **The space is determined**: two regluings by the same map are homeomorphic. -/
theorem nonempty_homeomorph_of_isRegluing {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {N N' : Type*}
    [TopologicalSpace N] [TopologicalSpace N'] (h : IsRegluing H₁ H₂ ψ N)
    (h' : IsRegluing H₁ H₂ ψ N') : Nonempty (N ≃ₜ N') :=
  h.elim fun a => h'.map fun b => a.trans b.symm

/-- **The pieces.**  For closed pieces and a homeomorphism of their intersection, a regluing is
the same as two closed embeddings of the pieces which cover the space and meet exactly in the
image of the intersection, glued by it. -/
theorem isRegluing_iff (h₁ : IsClosed H₁) (h₂ : IsClosed H₂)
    (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)) {N : Type*} [TopologicalSpace N] :
    IsRegluing H₁ H₂ ψ N ↔ ∃ (j₁ : H₁ → N) (j₂ : H₂ → N),
      IsClosedEmbedding j₁ ∧ IsClosedEmbedding j₂ ∧ range j₁ ∪ range j₂ = univ ∧
      range j₁ ∩ range j₂ = j₁ '' {x | (x : M) ∈ H₂} ∧
      ∀ x : ↥(H₁ ∩ H₂), j₁ ⟨x, x.2.1⟩ = j₂ ⟨ψ x, (ψ x).2.2⟩ :=
  ⟨fun h => h.exists_isClosedEmbedding h₁ h₂,
    fun ⟨_, _, a, b, c, d, e⟩ => .of_isClosedEmbedding a b c d e⟩

/-- Points of the intersection are glued only to their images: regluing two points by the identity
does not leave one. -/
theorem not_isRegluing_all_identified :
    ¬ IsRegluing (univ : Set (Fin 2)) univ id (Fin 1) := by
  rintro ⟨φ⟩
  let r : ↥(univ : Set (Fin 2)) ⊕ ↥(univ : Set (Fin 2)) →
      ↥(univ : Set (Fin 2)) ⊕ ↥(univ : Set (Fin 2)) → Prop := fun a b =>
    ∃ x : ↥((univ : Set (Fin 2)) ∩ univ), a = Sum.inl ⟨x, x.2.1⟩ ∧ b = Sum.inr ⟨x, x.2.2⟩
  let v : Quot r → Fin 2 := Quot.lift (Sum.elim Subtype.val Subtype.val) (by
    rintro _ _ ⟨x, rfl, rfl⟩
    rfl)
  have h := φ.symm.injective (Subsingleton.elim (φ.symm (Quot.mk r (Sum.inl ⟨0, trivial⟩)))
    (φ.symm (Quot.mk r (Sum.inl ⟨1, trivial⟩))))
  exact absurd (congrArg v h) (show (0 : Fin 2) ≠ 1 by decide)

/-- The result has no point outside the pieces. -/
theorem not_isRegluing_extra_point :
    ¬ IsRegluing (univ : Set (Fin 1)) univ id (Fin 2) := by
  rintro ⟨φ⟩
  let r : ↥(univ : Set (Fin 1)) ⊕ ↥(univ : Set (Fin 1)) →
      ↥(univ : Set (Fin 1)) ⊕ ↥(univ : Set (Fin 1)) → Prop := fun a b =>
    ∃ x : ↥((univ : Set (Fin 1)) ∩ univ), a = Sum.inl ⟨x, x.2.1⟩ ∧ b = Sum.inr ⟨x, x.2.2⟩
  have h : ∀ q : Quot r, q = Quot.mk r (Sum.inl ⟨0, trivial⟩) := by
    rintro ⟨a | a⟩
    · exact congrArg (fun x => Quot.mk r (Sum.inl x)) (Subsingleton.elim _ _)
    · refine (Quot.sound ⟨⟨0, trivial, trivial⟩, rfl, ?_⟩).symm
      exact congrArg Sum.inr (Subsingleton.elim _ _)
  exact absurd (φ.injective ((h (φ 0)).trans (h (φ 1)).symm)) (by decide)

/-- Disjoint pieces stay disjoint. -/
theorem not_isRegluing_pieces_identified :
    ¬ IsRegluing ({0} : Set (Fin 2)) {1} id (Fin 1) := by
  rintro ⟨φ⟩
  let r : ↥({0} : Set (Fin 2)) ⊕ ↥({1} : Set (Fin 2)) →
      ↥({0} : Set (Fin 2)) ⊕ ↥({1} : Set (Fin 2)) → Prop := fun a b =>
    ∃ x : ↥(({0} : Set (Fin 2)) ∩ {1}), a = Sum.inl ⟨x, x.2.1⟩ ∧ b = Sum.inr ⟨x, x.2.2⟩
  let side : Quot r → Bool := Quot.lift (Sum.elim (fun _ => false) fun _ => true) (by
    rintro _ _ ⟨x, -, -⟩
    exact absurd ((show (x : Fin 2) = 0 from x.2.1).symm.trans x.2.2) (by decide))
  have h := φ.symm.injective (Subsingleton.elim (φ.symm (Quot.mk r (Sum.inl ⟨0, rfl⟩)))
    (φ.symm (Quot.mk r (Sum.inr ⟨1, rfl⟩))))
  exact Bool.false_ne_true (congrArg side h)

/-- The pieces keep their topology: two separated points do not glue to the Sierpiński space. -/
theorem not_isRegluing_sierpinski :
    ¬ IsRegluing ({0} : Set (Fin 2)) {1} id Prop := by
  rintro ⟨φ⟩
  let r : ↥({0} : Set (Fin 2)) ⊕ ↥({1} : Set (Fin 2)) →
      ↥({0} : Set (Fin 2)) ⊕ ↥({1} : Set (Fin 2)) → Prop := fun a b =>
    ∃ x : ↥(({0} : Set (Fin 2)) ∩ {1}), a = Sum.inl ⟨x, x.2.1⟩ ∧ b = Sum.inr ⟨x, x.2.2⟩
  have hd : ∀ U : Set (Quot r), IsOpen U := fun U =>
    isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_discrete _)
  have hF : IsOpen ({False} : Set Prop) := φ.isOpen_image.1 (hd _)
  have key : ∀ U : Set Prop, IsOpen U → False ∈ U → True ∈ U := fun U hU => by
    induction hU with
    | basic V hV => rw [show V = {True} from hV]; simp
    | univ => exact fun _ => trivial
    | inter V W _ _ hV hW => exact fun h => ⟨hV h.1, hW h.2⟩
    | sUnion V _ hV => exact fun ⟨W, hW, h⟩ => ⟨W, hW, hV W hW h⟩
  simpa using key _ hF rfl

/-- **The direction.**  Let a segment hang below the first and one stand above the second of
three points, `A` being the first and `B` the second piece, and let `ψ` send each point to the
next in cyclic order.  Regluing by `ψ` joins the segments; regluing by the inverse does not. -/
theorem isRegluing_direction :
    let A : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Icc (-1) 0 ∪ {(1, 0), (2, 0)}
    let B : Set (ℝ × ℝ) := ({1} : Set ℝ) ×ˢ Icc 0 1 ∪ {(0, 0), (2, 0)}
    let N : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Icc (-1) 1 ∪ {(1, 0), (2, 0)}
    ∀ ψ ψ' : ↥(A ∩ B) → ↥(A ∩ B),
      (∀ x : ↥(A ∩ B), ((x : ℝ × ℝ) = (0, 0) → (ψ x : ℝ × ℝ) = (1, 0)) ∧
        ((x : ℝ × ℝ) = (1, 0) → (ψ x : ℝ × ℝ) = (2, 0)) ∧
        ((x : ℝ × ℝ) = (2, 0) → (ψ x : ℝ × ℝ) = (0, 0))) →
      (∀ x, ψ' (ψ x) = x) →
      IsRegluing A B ψ N ∧ ¬ IsRegluing A B ψ' N := by
  classical
  intro A B N ψ ψ' hψ hψ'
  have hAB : ∀ x : ℝ × ℝ, x ∈ A ∩ B → x = (0, 0) ∨ x = (1, 0) ∨ x = (2, 0) := by
    rintro ⟨u, v⟩ ⟨hA, hB⟩
    rcases hA with ⟨hu, -⟩ | h | h
    · rcases hB with ⟨hu', -⟩ | h' | h'
      · exact absurd ((hu : u = 0).symm.trans hu') (by norm_num)
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have m0 : ((0, 0) : ℝ × ℝ) ∈ A ∩ B := ⟨Or.inl ⟨rfl, by norm_num⟩, Or.inr (Or.inl rfl)⟩
  have m1 : ((1, 0) : ℝ × ℝ) ∈ A ∩ B := ⟨Or.inr (Or.inl rfl), Or.inl ⟨rfl, by norm_num⟩⟩
  have m2 : ((2, 0) : ℝ × ℝ) ∈ A ∩ B := ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
  constructor
  · have hAN : A ⊆ N := union_subset_union (prod_mono subset_rfl
      (Icc_subset_Icc_right zero_le_one)) subset_rfl
    let f : ℝ × ℝ → ℝ × ℝ := fun p =>
      if p.1 ≤ 1 / 2 then (p.1 + 2, p.2) else (p.1 - 1, p.2)
    have fN : ∀ p ∈ B, f p ∈ N := by
      rintro ⟨u, v⟩ (⟨hu, hv⟩ | h | h)
      · obtain rfl : u = 1 := hu
        refine Or.inl ?_
        simp only [f]
        rw [if_neg (by norm_num)]
        exact ⟨by norm_num, ⟨by linarith [hv.1], hv.2⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        simp [f, N]
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (h : (u, v) = (2, 0))
        refine Or.inr (Or.inl ?_)
        simp only [f]
        rw [if_neg (by norm_num)]
        norm_num
    have hBc : IsCompact B := (isCompact_singleton.prod isCompact_Icc).union (toFinite _).isCompact
    have hAc : IsCompact A := (isCompact_singleton.prod isCompact_Icc).union (toFinite _).isCompact
    have := isCompact_iff_compactSpace.1 hAc
    have := isCompact_iff_compactSpace.1 hBc
    let j₁ : A → N := fun p => ⟨p, hAN p.2⟩
    let j₂ : B → N := fun p => ⟨f p, fN p p.2⟩
    have hf : Continuous fun p : B => f p := by
      have hside : ∀ p : B, (p : ℝ × ℝ).1 ≠ 1 / 2 := by
        rintro ⟨⟨u, v⟩, hp⟩ (hmid : u = 1 / 2)
        rcases hp with hu | h | h
        · exact absurd ((hu.1 : u = 1).symm.trans hmid) (by norm_num)
        · exact absurd ((congrArg Prod.fst h).symm.trans hmid) (by norm_num)
        · exact absurd ((congrArg Prod.fst (h : (u, v) = (2, 0))).symm.trans hmid) (by norm_num)
      simp only [f]
      exact continuous_if_le (by fun_prop) continuous_const (by fun_prop) (by fun_prop)
        fun p h => absurd h (hside p)
    have finj : ∀ p ∈ B, ∀ q ∈ B, f p = f q → p = q := by
      have hfst : ∀ p ∈ B, p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 := by
        rintro ⟨u, v⟩ (⟨hu, -⟩ | h | h)
        · exact Or.inr (Or.inl hu)
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr (Or.inr (congrArg Prod.fst (h : (u, v) = (2, 0))))
      intro p hp q hq h
      rcases hfst p hp with e | e | e <;> rcases hfst q hq with e' | e' | e' <;>
        (simp only [f, e, e'] at h; norm_num at h;
          first | exact Prod.ext (e.trans e'.symm) h | skip)
    refine .of_isClosedEmbedding (j₁ := j₁) (j₂ := j₂)
      ((Continuous.subtype_mk continuous_subtype_val _).isClosedEmbedding
        (fun p q h => Subtype.ext (congrArg (fun r : N => (r : ℝ × ℝ)) h)))
      ((hf.subtype_mk _).isClosedEmbedding
        (fun p q h => Subtype.ext (finj _ p.2 _ q.2 (congrArg (fun r : N => (r : ℝ × ℝ)) h))))
      (eq_univ_of_forall ?_) ?_ ?_
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩ | h⟩
      · obtain rfl : u = 0 := hu
        rcases le_total v 0 with h | h
        · exact Or.inl ⟨⟨(0, v), Or.inl ⟨rfl, hv.1, h⟩⟩, rfl⟩
        · refine Or.inr ⟨⟨(1, v), Or.inl ⟨rfl, h, hv.2⟩⟩, Subtype.ext ?_⟩
          simp only [j₂, f]
          rw [if_neg (by norm_num)]
          norm_num
      · exact Or.inl ⟨⟨(u, v), Or.inr h⟩, rfl⟩
    · have himage : ∀ x : ↥(A ∩ B), (f (ψ x) : ℝ × ℝ) = x := fun x => by
        rcases hAB x x.2 with h | h | h
        · rw [(hψ x).1 h, h]; simp only [f]; rw [if_neg (by norm_num)]; norm_num
        · rw [(hψ x).2.1 h, h]; simp only [f]; rw [if_neg (by norm_num)]; norm_num
        · rw [(hψ x).2.2 h, h]; simp [f]
      refine subset_antisymm ?_ ?_
      · rintro p ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
        refine ⟨a, ?_, rfl⟩
        have hab : f b = a := congrArg (fun r : N => (r : ℝ × ℝ)) hb
        obtain ⟨⟨u, v⟩, hb'⟩ := b
        rcases hb' with ⟨hu, hv⟩ | h | h
        · obtain rfl : u = 1 := hu
          simp only [f] at hab
          rw [if_neg (by norm_num), show (1 : ℝ) - 1 = 0 by norm_num] at hab
          rcases (show (0, v) ∈ A from hab ▸ a.2) with ⟨-, hv'⟩ | h | h
          · obtain rfl : v = 0 := le_antisymm hv'.2 hv.1
            rw [mem_ofPred_eq, ← hab]
            exact m0.2
          · exact absurd (congrArg Prod.fst h) (by norm_num)
          · exact absurd (congrArg Prod.fst (h : (0, v) = ((2, 0) : ℝ × ℝ))) (by norm_num)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
          simp [f] at hab
          rw [mem_ofPred_eq, ← hab]
          exact m2.2
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (h : (u, v) = (2, 0))
          simp only [f] at hab
          rw [if_neg (by norm_num)] at hab
          norm_num at hab
          rw [mem_ofPred_eq, ← hab]
          exact m1.2
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨⟨a, rfl⟩, ⟨⟨_, (ψ ⟨a, a.2, ha⟩).2.2⟩, Subtype.ext (himage ⟨a, a.2, ha⟩)⟩⟩
    · intro x
      refine Subtype.ext ?_
      rcases hAB x x.2 with h | h | h
      · simp only [j₁, j₂, f]; rw [(hψ x).1 h, h, if_neg (by norm_num)]; norm_num
      · simp only [j₁, j₂, f]; rw [(hψ x).2.1 h, h, if_neg (by norm_num)]; norm_num
      · simp only [j₁, j₂, f]; rw [(hψ x).2.2 h, h]; simp
  · intro hN
    have hψ'' : ∀ x, ψ (ψ' x) = x := fun x => by
      have hs : Function.Surjective ψ := by
        intro y
        rcases hAB y y.2 with h | h | h
        · exact ⟨⟨_, m2⟩, Subtype.ext (((hψ _).2.2 rfl).trans h.symm)⟩
        · exact ⟨⟨_, m0⟩, Subtype.ext (((hψ _).1 rfl).trans h.symm)⟩
        · exact ⟨⟨_, m1⟩, Subtype.ext (((hψ _).2.1 rfl).trans h.symm)⟩
      obtain ⟨y, rfl⟩ := hs x
      rw [hψ']
    have : Finite ↥(A ∩ B) :=
      ((toFinite {(0, 0), (1, 0), (2, 0)}).subset fun x hx => hAB x hx).to_subtype
    let Ψ : ↥(A ∩ B) ≃ₜ ↥(A ∩ B) :=
      ⟨⟨ψ', ψ, hψ'', hψ'⟩, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
    have hclosed : ∀ {a b : ℝ} (c : ℝ) (s : Set (ℝ × ℝ)), s.Finite →
        IsClosed (({c} : Set ℝ) ×ˢ Icc a b ∪ s) := fun c s hs =>
      (isClosed_singleton.prod isClosed_Icc).union hs.isClosed
    obtain ⟨j₁, j₂, h₁, h₂, hu, hi, hg⟩ := IsRegluing.exists_isClosedEmbedding
      (ψ := Ψ) (hclosed 0 _ (toFinite _)) (hclosed 1 _ (toFinite _)) hN
    let x0 : ↥(A ∩ B) := ⟨_, m0⟩
    let x1 : ↥(A ∩ B) := ⟨_, m1⟩
    let x2 : ↥(A ∩ B) := ⟨_, m2⟩
    have e1 : ψ x0 = x1 := Subtype.ext ((hψ x0).1 rfl)
    have e2 : ψ x1 = x2 := Subtype.ext ((hψ x1).2.1 rfl)
    have e0 : ψ x2 = x0 := Subtype.ext ((hψ x2).2.2 rfl)
    have hg0 : j₁ ⟨_, m1.1⟩ = j₂ ⟨_, m0.2⟩ := (hg x1).trans (congrArg j₂ (Subtype.ext
      (congrArg (fun y : ↥(A ∩ B) => (y : ℝ × ℝ)) (e1 ▸ hψ' x0))))
    have hg2 : j₁ ⟨_, m0.1⟩ = j₂ ⟨_, m2.2⟩ := (hg x0).trans (congrArg j₂ (Subtype.ext
      (congrArg (fun y : ↥(A ∩ B) => (y : ℝ × ℝ)) (e0 ▸ hψ' x2))))
    -- the segment below and everything else
    let a : Set N := j₁ '' {p | (p : ℝ × ℝ).1 = 0}
    have := isCompact_iff_compactSpace.1
      (show IsCompact A from (isCompact_singleton.prod isCompact_Icc).union (toFinite _).isCompact)
    have ha : IsClosed a := h₁.isClosedMap _ (isClosed_eq (by fun_prop) continuous_const)
    have hAfst : ∀ p : A, (p : ℝ × ℝ).1 = 0 ∨ (p : ℝ × ℝ).1 = 1 ∨ (p : ℝ × ℝ).1 = 2 := by
      rintro ⟨⟨u, v⟩, ⟨hu, -⟩ | h | h⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl (congrArg Prod.fst h))
      · exact Or.inr (Or.inr (congrArg Prod.fst (h : (u, v) = (2, 0))))
    let c : Set N := j₁ '' {p | 1 ≤ (p : ℝ × ℝ).1} ∪ j₂ '' {p | (p : ℝ × ℝ).1 ≤ 1}
    have hc : IsClosed c := (h₁.isClosedMap _ (isClosed_le continuous_const (by fun_prop))).union
      (h₂.isClosedMap _ (isClosed_le (by fun_prop) continuous_const))
    have hac : ∀ n, n ∈ a → n ∈ c → False := by
      rintro n ⟨p, hp, rfl⟩ (⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩)
      · rw [h₁.injective hqp] at hq
        exact absurd (show (1 : ℝ) ≤ 0 from hp ▸ hq) (by norm_num)
      · obtain ⟨r, hr, hrp⟩ := hi.subset ⟨mem_range_self p, ⟨q, hqp⟩⟩
        have hrp' := h₁.injective hrp
        have hp0 : (p : ℝ × ℝ) = (0, 0) := by
          rcases hAB p ⟨p.2, hrp' ▸ hr⟩ with h | h | h
          · exact h
          · exact absurd ((congrArg Prod.fst h).symm.trans hp) (by norm_num)
          · exact absurd ((congrArg Prod.fst h).symm.trans hp) (by norm_num)
        have hpq : q = ⟨_, m2.2⟩ := h₂.injective (hqp.trans
          ((congrArg j₁ (Subtype.ext hp0)).trans hg2))
        rw [hpq] at hq
        exact absurd (show (2 : ℝ) ≤ 1 from hq) (by norm_num)
    have hcov : ∀ n, n ∈ a ∪ c := by
      intro n
      have hn : n ∈ range j₁ ∪ range j₂ := hu ▸ mem_univ n
      rcases hn with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · rcases hAfst p with h | h | h
        · exact Or.inl ⟨p, h, rfl⟩
        · exact Or.inr (Or.inl ⟨p, h.ge, rfl⟩)
        · exact Or.inr (Or.inl ⟨p, show (1 : ℝ) ≤ _ by rw [h]; norm_num, rfl⟩)
      · obtain ⟨⟨u, v⟩, ⟨hu', hv⟩ | h | h⟩ := q
        · exact Or.inr (Or.inr ⟨_, (le_of_eq (hu' : u = 1)), rfl⟩)
        · refine Or.inr (Or.inr ⟨_, ?_, rfl⟩)
          exact (congrArg Prod.fst h).le.trans zero_le_one
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (h : (u, v) = (2, 0))
          exact Or.inl ⟨_, rfl, hg2⟩
    -- the long segment of `N` is connected, and each hanging segment lands in it
    let L : Set N := {n | (n : ℝ × ℝ).1 = 0}
    have hL : IsPreconnected L := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert (isPreconnected_singleton (x := (0 : ℝ))).prod (isPreconnected_Icc (a := (-1 : ℝ))
        (b := 1)) using 1
      ext ⟨u, v⟩
      constructor
      · rintro ⟨⟨⟨u', v'⟩, hn⟩, h0, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 heq
        rcases hn with h | h | h
        · exact h
        · exact absurd ((congrArg Prod.fst h).symm.trans h0) (by norm_num)
        · exact absurd ((congrArg Prod.fst (h : _ = ((2, 0) : ℝ × ℝ))).symm.trans h0) (by norm_num)
      · exact fun h => ⟨⟨(u, v), Or.inl h⟩, h.1, rfl⟩
    have land : ∀ {K : Set (ℝ × ℝ)} (j : K → N), Continuous j → Function.Injective j →
        ∀ S : Set K, IsPreconnected S → ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∃ r ∈ S, j r ∈ L := by
      intro K j hj hjn S hS p hp q hq hpq
      by_contra hno
      push Not at hno
      have hfst : ∀ r ∈ S, (j r : ℝ × ℝ) = (1, 0) ∨ (j r : ℝ × ℝ) = (2, 0) := fun r hr => by
        rcases (j r).2 with ⟨h, -⟩ | h | h
        · exact absurd (h : _ = (0 : ℝ)) (hno r hr)
        · exact Or.inl h
        · exact Or.inr h
      have key : (j p : ℝ × ℝ).1 = (j q : ℝ × ℝ).1 := by
        by_contra hne
        have hrange : (3 / 2 : ℝ) ∈ uIcc ((j p : ℝ × ℝ).1) ((j q : ℝ × ℝ).1) := by
          rcases hfst p hp with h | h <;> rcases hfst q hq with h' | h' <;>
            simp only [h, h'] at hne ⊢ <;> first | exact absurd trivial hne | norm_num [mem_uIcc]
        obtain ⟨r, hr, hre⟩ := ((hS.image (fun r => (j r : ℝ × ℝ).1)
          (by fun_prop))).ordConnected.uIcc_subset (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
            hrange
        rcases hfst r hr with h | h <;> simp only [h] at hre <;> norm_num at hre
      refine hpq (hjn (Subtype.ext ?_))
      rcases hfst p hp with h | h <;> rcases hfst q hq with h' | h' <;>
        rw [h, h'] at key <;> first | exact h.trans h'.symm | norm_num at key
    obtain ⟨p, hp, hpL⟩ : ∃ p ∈ {p : A | (p : ℝ × ℝ).1 = 0}, j₁ p ∈ L := by
      refine land j₁ h₁.continuous h₁.injective _ ?_ ⟨(0, -1), Or.inl ⟨rfl, by norm_num⟩⟩ rfl
        ⟨_, m0.1⟩ rfl (fun h => absurd (congrArg (fun r : A => (r : ℝ × ℝ).2) h) (by norm_num))
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert (isPreconnected_singleton (x := (0 : ℝ))).prod (isPreconnected_Icc (a := (-1 : ℝ))
        (b := 0)) using 1
      ext ⟨u, v⟩
      constructor
      · rintro ⟨⟨⟨u', v'⟩, hn⟩, h0, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 heq
        rcases hn with h | h | h
        · exact h
        · exact absurd ((congrArg Prod.fst h).symm.trans h0) (by norm_num)
        · exact absurd ((congrArg Prod.fst (h : _ = ((2, 0) : ℝ × ℝ))).symm.trans h0) (by norm_num)
      · exact fun h => ⟨⟨(u, v), Or.inl h⟩, h.1, rfl⟩
    obtain ⟨q, hq, hqL⟩ : ∃ q ∈ {q : B | (q : ℝ × ℝ).1 = 1}, j₂ q ∈ L := by
      refine land j₂ h₂.continuous h₂.injective _ ?_ ⟨(1, 1), Or.inl ⟨rfl, by norm_num⟩⟩ rfl
        ⟨_, m1.2⟩ rfl (fun h => absurd (congrArg (fun r : B => (r : ℝ × ℝ).2) h) (by norm_num))
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert (isPreconnected_singleton (x := (1 : ℝ))).prod (isPreconnected_Icc (a := (0 : ℝ))
        (b := 1)) using 1
      ext ⟨u, v⟩
      constructor
      · rintro ⟨⟨⟨u', v'⟩, hn⟩, h0, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 heq
        rcases hn with h | h | h
        · exact h
        · exact absurd ((congrArg Prod.fst h).symm.trans h0) (by norm_num)
        · exact absurd ((congrArg Prod.fst (h : _ = ((2, 0) : ℝ × ℝ))).symm.trans h0) (by norm_num)
      · exact fun h => ⟨⟨(u, v), Or.inl h⟩, h.1, rfl⟩
    obtain ⟨n, -, hna, hnc⟩ := isPreconnected_closed_iff.1 hL a c ha hc (fun n _ => hcov n)
      ⟨_, hpL, ⟨p, hp, rfl⟩⟩ ⟨_, hqL, Or.inr ⟨q, le_of_eq hq, rfl⟩⟩
    exact hac n hna hnc

/-- A Heegaard splitting of the 3-sphere can be reglued by every homeomorphism of its surface,
to a compact space in which both handlebodies are closed subspaces. -/
theorem exists_isRegluing_sphere_homeomorph (g : ℕ) :
    ∃ H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsHeegaardSplitting g H₁ H₂ ∧ ∀ ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂),
        ∃ (N : Type) (_ : TopologicalSpace N), IsRegluing H₁ H₂ ψ N ∧ CompactSpace N ∧
          ∃ (j₁ : H₁ → N) (j₂ : H₂ → N), IsClosedEmbedding j₁ ∧ IsClosedEmbedding j₂ := by
  obtain ⟨H₁, H₂, h⟩ := exists_isHeegaardSplitting_sphere g
  refine ⟨H₁, H₂, h, fun ψ => ⟨_, inferInstance, ⟨Homeomorph.refl _⟩, ?_, ?_⟩⟩
  · have := isCompact_iff_compactSpace.1 h.isCompact_fst
    have := isCompact_iff_compactSpace.1 h.isCompact_snd
    infer_instance
  · obtain ⟨j₁, j₂, a, b, -⟩ := IsRegluing.exists_isClosedEmbedding h.isCompact_fst.isClosed
      h.isCompact_snd.isClosed (ψ := ψ) ⟨Homeomorph.refl _⟩
    exact ⟨j₁, j₂, a, b⟩

/-- A circle cut into two arcs and reglued by the exchange of their endpoints is again a circle,
although the map that glues is not the identity. -/
theorem exists_isRegluing_circle_exchange :
    ∃ (H₁ H₂ : Set Circle) (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)),
      H₁ ∪ H₂ = univ ∧ (H₁ ∩ H₂).Nonempty ∧ (∀ x, ψ x ≠ x) ∧ IsRegluing H₁ H₂ ψ Circle := by
  let H₁ : Set Circle := {z | 0 ≤ (z : ℂ).im}
  let H₂ : Set Circle := {z | (z : ℂ).im ≤ 0}
  have h₁ : IsClosed H₁ := isClosed_le continuous_const (by fun_prop)
  have h₂ : IsClosed H₂ := isClosed_le (by fun_prop) continuous_const
  have him : ∀ x : ↥(H₁ ∩ H₂), ((x : Circle) : ℂ).im = 0 := fun x => le_antisymm x.2.2 x.2.1
  let f : Circle ≃ₜ Circle :=
    ((Homeomorph.inv Circle).trans (Homeomorph.mulRight (Circle.exp Real.pi)))
  have hf : ∀ z : Circle, (f z : ℂ) = -(starRingEnd ℂ) (z : ℂ) := fun z => by
    simp [f, Circle.coe_exp, Complex.exp_pi_mul_I, Complex.inv_def, Circle.normSq_coe]
  have hf2 : ∀ z : Circle, (f z : ℂ).im = (z : ℂ).im := fun z => by simp [hf]
  let ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂) := f.subtype fun z => by
    simp only [H₁, H₂, mem_inter_iff, mem_ofPred_eq, hf2]
  have hψ : ∀ x, (ψ x : Circle) = f x := fun x => rfl
  refine ⟨H₁, H₂, ψ, eq_univ_of_forall fun z => le_total 0 (z : ℂ).im,
    ⟨1, by simp [H₁], by simp [H₂]⟩, fun x h => ?_, IsRegluing.of_isClosedEmbedding
      (j₁ := Subtype.val) (j₂ := fun y => f y) h₁.isClosedEmbedding_subtypeVal
      (f.isClosedEmbedding.comp h₂.isClosedEmbedding_subtypeVal) ?_ ?_ fun x => ?_⟩
  · have h' := congrArg (fun y : ↥(H₁ ∩ H₂) => ((y : Circle) : ℂ).re) h
    simp [hψ, hf] at h'
    have hn := Circle.normSq_coe (x : Circle)
    rw [Complex.normSq_apply, him x] at hn
    nlinarith
  · refine eq_univ_of_forall fun z => ?_
    rcases le_total 0 (z : ℂ).im with h | h
    · exact Or.inl ⟨⟨z, h⟩, rfl⟩
    · refine Or.inr ⟨⟨f.symm z, show (f.symm z : ℂ).im ≤ 0 from ?_⟩, f.apply_symm_apply z⟩
      exact (hf2 (f.symm z)).symm.le.trans ((congrArg (fun w : Circle => (w : ℂ).im)
        (f.apply_symm_apply z)).le.trans h)
  · ext z
    simp only [mem_inter_iff, mem_range, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, rfl⟩, b, hb⟩
      refine ⟨a, show ((a : Circle) : ℂ).im ≤ 0 from ?_, rfl⟩
      rw [← hb, hf2]
      exact b.2
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨a, rfl⟩, ⟨f.symm a, show (f.symm a : ℂ).im ≤ 0 from ?_⟩, f.apply_symm_apply _⟩
      exact (hf2 (f.symm a)).symm.le.trans ((congrArg (fun w : Circle => (w : ℂ).im)
        (f.apply_symm_apply _)).le.trans ha)
  · refine Circle.ext ?_
    simp [hψ, hf, map_neg]

end Manifold3.RegluingSanity
