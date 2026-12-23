import Canon.Lemmas.Links5.Connection.Dimension
import Canon.Lemmas.Links5.Proofs.Connection.Monoidal

/-!
# Published connections as connections of the proofs

A published connection may have no vertical edge at all. All the others come from connections of the
proofs: the dimension that the proofs ask for exists by the theorem of Perron and Frobenius.

## Main definitions

* `Links5.ofPublished`: a published connection as a connection of the proofs.

## Main results

* `Links5.essImage_toPublished_iff`: the published connections that come from the proofs.
-/

open CategoryTheory
open scoped Matrix ComplexConjugate

noncomputable section

namespace Links5

open Published5 Subfactor

variable {K : StringGraph} {hK : K.IsConnected} {b : K.V} {hb : K.start b}
  (α : Published5.Connection (pointedGraph hK hb) (pointedGraph hK hb))

/-- All vertical edges of a connection. -/
abbrev AllEdges : Type := (x : K.V) × (z : K.V) × α.Edge x z

/-- The vertical edges between two vertices as members of the family of all vertical edges. -/
def toFibre (x z : K.V) :
    α.Edge x z ≃ Fibre (fun e : AllEdges α => e.1) (fun e : AllEdges α => e.2.1) x z :=
  .ofBijective (fun m => ⟨⟨x, z, m⟩, rfl, rfl⟩)
    ⟨fun m m' h => by simpa using congrArg Subtype.val h, fun ⟨⟨_, _, m⟩, h, h'⟩ => by
      obtain rfl : _ = x := h
      obtain rfl : _ = z := h'
      exact ⟨m, rfl⟩⟩

/-- The value of a cell with the given left and right edges. -/
def cellValue (e e' : AllEdges α) : ℂ :=
  if h : K.adj e.1 e'.1 ∧ K.adj e.2.1 e'.2.1 then conj (α.val ⟨h.1⟩ e.2.2 e'.2.2 ⟨h.2⟩) else 0

theorem cellValue_mk {x y z w : K.V} (k : K.adj x y) (l : K.adj z w) (m : α.Edge x z)
    (m' : α.Edge y w) :
    cellValue α ⟨x, z, m⟩ ⟨y, w, m'⟩ = conj (α.val ⟨k⟩ m m' ⟨l⟩) := dif_pos ⟨k, l⟩

theorem sum_cellValue_left {x z₁ z₂ w : K.V} (m₁ : α.Edge x z₁) (m₂ : α.Edge x z₂) (l₁ : K.adj z₁ w)
    (l₂ : K.adj z₂ w) :
    ∑ e : AllEdges α, (if e.2.1 = w then
      cellValue α ⟨x, z₁, m₁⟩ e * conj (cellValue α ⟨x, z₂, m₂⟩ e) else 0) =
        if (⟨x, z₁, m₁⟩ : AllEdges α) = ⟨x, z₂, m₂⟩ then 1 else 0 := by
  refine (sum_relFibre (fun e : AllEdges α => e.1) (fun e => e.2.1) K.adj x w (fun e =>
    cellValue α ⟨x, z₁, m₁⟩ e * conj (cellValue α ⟨x, z₂, m₂⟩ e)) fun e h => ?_).symm.trans ?_
  · exact mul_eq_zero_of_left (dif_neg fun h' => h h'.1) _
  · refine (Fintype.sum_equiv (Equiv.sigmaCongrRight fun y =>
      (Equiv.refl (PLift (K.adj x y))).prodCongr (toFibre α y w)) (fun p =>
        conj (α.val p.2.1 m₁ p.2.2 ⟨l₁⟩) * α.val p.2.1 m₂ p.2.2 ⟨l₂⟩) _ fun p => ?_).symm.trans ?_
    · refine (congrArg₂ (· * ·) (cellValue_mk α p.2.1.down l₁ m₁ p.2.2)
        ((congrArg conj (cellValue_mk α p.2.1.down l₂ m₂ p.2.2)).trans (Complex.conj_conj _))).symm
    · refine (congrFun (congrFun (α.conjTranspose_mul_matrix x w) ⟨z₁, m₁, ⟨l₁⟩⟩)
        ⟨z₂, m₂, ⟨l₂⟩⟩).trans (Matrix.one_apply.trans (if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl))
      · exact congrArg (fun q : Prolong (α.Edge x) (fun z w => PLift (K.adj z w)) w =>
          (⟨x, q.1, q.2.1⟩ : AllEdges α)) h
      · cases h
        rfl

theorem sum_cellValue_right {x y₁ y₂ w : K.V} (m₁ : α.Edge y₁ w) (m₂ : α.Edge y₂ w)
    (k₁ : K.adj x y₁) (k₂ : K.adj x y₂) :
    ∑ e : AllEdges α, (if e.1 = x then
      conj (cellValue α e ⟨y₁, w, m₁⟩) * cellValue α e ⟨y₂, w, m₂⟩ else 0) =
        if (⟨y₁, w, m₁⟩ : AllEdges α) = ⟨y₂, w, m₂⟩ then 1 else 0 := by
  refine (sum_fibreRel (fun e : AllEdges α => e.1) (fun e => e.2.1) K.adj x w (fun e =>
    conj (cellValue α e ⟨y₁, w, m₁⟩) * cellValue α e ⟨y₂, w, m₂⟩) fun e h => ?_).symm.trans ?_
  · exact mul_eq_zero_of_right _ (dif_neg fun h' => h h'.2)
  · refine (Fintype.sum_equiv (Equiv.sigmaCongrRight fun z => (toFibre α x z).prodCongr
      (Equiv.refl (PLift (K.adj z w)))) (fun p => α.val ⟨k₁⟩ p.2.1 m₁ p.2.2 *
        conj (α.val ⟨k₂⟩ p.2.1 m₂ p.2.2)) _ fun p => ?_).symm.trans ?_
    · refine (congrArg₂ (· * ·) ((congrArg conj (cellValue_mk α k₁ p.2.2.down p.2.1 m₁)).trans
        (Complex.conj_conj _)) (cellValue_mk α k₂ p.2.2.down p.2.1 m₂)).symm
    · refine (congrFun (congrFun (α.matrix_mul_conjTranspose x w) ⟨y₁, ⟨k₁⟩, m₁⟩)
        ⟨y₂, ⟨k₂⟩, m₂⟩).trans (Matrix.one_apply.trans (if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl))
      · exact congrArg (fun q : Prolong (fun y => PLift (K.adj x y)) α.Edge w =>
          (⟨q.1, w, q.2.2⟩ : AllEdges α)) h
      · cases h
        rfl

theorem exists_dimension_allEdges {x₀ z₀ : K.V} (m : α.Edge x₀ z₀) : ∃ d, 0 < d ∧
    (∀ x, ∑ e : AllEdges α, (if e.1 = x then K.μ e.2.1 else 0) = d * K.μ x) ∧
      ∀ z, ∑ e : AllEdges α, (if e.2.1 = z then K.μ e.1 else 0) = d * K.μ z := by
  obtain ⟨d, h0, h1, h2⟩ := exists_dimension α m
  have h3 : ∀ {I : Type} [Fintype I] (n : I → ℕ) (f : I → K.V) (x : K.V),
      ∑ i, n i * (K.μ (f i) / K.μ b) = d * (K.μ x / K.μ b) → ∑ i, n i * K.μ (f i) = d * K.μ x :=
    fun n f x h => by
      simp only [← mul_div_assoc, ← Finset.sum_div] at h
      exact (div_left_inj' (K.μ_pos b).ne').1 h
  refine ⟨d, h0, fun x => (Eq.trans ?_ (h3 (fun z => Fintype.card (α.Edge x z)) id x (h1 x))),
    fun z => (Eq.trans ?_ (h3 (fun x => Fintype.card (α.Edge x z)) id z (h2 z)))⟩
  · simp only [Fintype.sum_sigma]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ h
      simp [h]
    · simp
  · simp only [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ h
      simp [h]
    · simp

/-- A published connection with at least one vertical edge as a connection of the proofs. -/
def ofPublished {x₀ z₀ : K.V} (m : α.Edge x₀ z₀) : Subfactor.Connection K K where
  E := AllEdges α
  s e := e.1
  t e := e.2.1
  start_iff e := (decide_eq_decide.1 (Bool.not_inj (α.odd_of_edge e.2.2))).symm
  W := cellValue α
  W_eq_zero _ _ h := dif_neg h
  unitary_left := by
    rintro ⟨x, z₁, m₁⟩ ⟨_, z₂, m₂⟩ w ⟨rfl⟩ l₁ l₂
    exact sum_cellValue_left α m₁ m₂ l₁ l₂
  unitary_right := by
    rintro ⟨y₁, w, m₁⟩ ⟨y₂, _, m₂⟩ x ⟨rfl⟩ k₁ k₂
    exact sum_cellValue_right α m₁ m₂ k₁ k₂
  flip := by
    rintro ⟨x, z, m⟩ ⟨y, w, m'⟩
    by_cases h : K.adj x y ∧ K.adj z w
    · rw [cellValue_mk α h.1 h.2, cellValue_mk α (K.adj_symm h.1) (K.adj_symm h.2)]
      have h1 := congrArg conj (α.val_rev ⟨h.1⟩ m m' ⟨h.2⟩)
      have h2 : K.μ x / K.μ b * (K.μ w / K.μ b) / (K.μ y / K.μ b * (K.μ z / K.μ b)) =
          K.μ x * K.μ w / (K.μ y * K.μ z) := by
        rw [div_mul_div_comm, div_mul_div_comm,
          div_div_div_cancel_right₀ (mul_self_ne_zero.2 (K.μ_pos b).ne')]
      rw [map_mul, Complex.conj_ofReal, h2] at h1
      exact h1
    · rw [cellValue, cellValue, dif_neg h, dif_neg fun h' => h ⟨K.adj_symm h'.1, K.adj_symm h'.2⟩,
        map_zero, mul_zero]
  dim := Classical.choose (exists_dimension_allEdges α m)
  dim_pos := (Classical.choose_spec (exists_dimension_allEdges α m)).1
  sum_μ_t := (Classical.choose_spec (exists_dimension_allEdges α m)).2.1
  sum_μ_s := (Classical.choose_spec (exists_dimension_allEdges α m)).2.2
  β_eq := rfl

/-- A published connection and the connection of the proofs that belongs to it. -/
def publishedIso {x₀ z₀ : K.V} (m : α.Edge x₀ z₀) :
    (show ConnectionCategory (pointedGraph hK hb) from α) ≅
      (toPublished hK hb).obj (ofPublished α m) :=
  relabelIso (toFibre α) fun k m₁ m₂ l =>
    (congrArg conj (cellValue_mk α k.down l.down m₁ m₂)).trans (Complex.conj_conj _)

/-- **The published connections that come from the connections of the proofs are those with at least
one vertical edge.** -/
theorem essImage_toPublished_iff (α : ConnectionCategory (pointedGraph hK hb)) :
    (toPublished hK hb).essImage α ↔
      ∃ x z, Nonempty (Published5.Connection.Edge (K := pointedGraph hK hb) α x z) := by
  refine ⟨fun ⟨γ, ⟨i⟩⟩ => ?_, fun ⟨x, z, ⟨m⟩⟩ => ⟨ofPublished α m, ⟨(publishedIso α m).symm⟩⟩⟩
  have h1 : ∃ e : (show Subfactor.Connection K K from γ).E, True := by
    by_contra h
    have h2 := Subfactor.Connection.sum_μ_t (K := K) (L := K) γ b
    rw [Finset.sum_eq_zero fun e _ => absurd ⟨e, trivial⟩ h] at h2
    exact (mul_pos (Subfactor.Connection.dim_pos (K := K) (L := K) γ) (K.μ_pos b)).ne h2
  obtain ⟨e, -⟩ := h1
  exact ⟨_, _, nonempty_edge_of_iso i ⟨e, rfl, rfl⟩⟩

end Links5
