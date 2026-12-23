/-
The U-turn move on a curve system of a triangulated surface: an innermost returning piece.
-/
import Canon.Lemmas.Surface.NormalCurve.UTurn.Defs
import Canon.Lemmas.Surface.NormalCurve.CurveSystem
import Canon.Lemmas.Surface.NormalCurve.CutPoints
import Canon.Lemmas.Surface.NormalCurvePieces
import Canon.Lemmas.Topology.TriangleCrossingSide

/-!
# An innermost returning piece

Let `γ` be a curve system of a triangulated surface which meets the edges in finitely many
points, with a cut structure for every curve which meets an edge.  A piece of a cut structure is
*returning* when it starts and ends on the same side of its face.  If there is a returning piece,
there is an *innermost* one: no point of the curves lies on its side strictly between its two
ends (`Surface.IdealTriangulation.IsInnermostReturn`).  For an edge-transverse curve system of
a smoothly triangulated surface the cut structures exist, and a curve with a returning piece in
the sense of `Surface.IdealTriangulation.HasNoReturn` has a returning piece of its cut
structure.

The proof is by induction on the number of points of the curves on the side strictly between
the two ends of a returning piece.  Such a point is a cut point of a curve of the system; one of
the two pieces of this curve at the cut point lies in the triangle of the returning piece, on
its side.  It is disjoint from the returning piece, so its other end lies on the side between
the two ends as well (`stdSimplex.exists_eq_of_interlaced_side`): it is a returning piece with
fewer points of the curves between its ends.

## Main statements

* `Surface.IdealTriangulation.eq_of_faceMap_eq_of_side`: the characteristic map of a face is
  injective on each side of the triangle.
* `Surface.IdealTriangulation.IsCutStructure.exists_eq_add_mul_of_lift_eq`: two pieces of a cut
  structure of a simple closed curve which lie in the same face and have a common point in the
  triangle differ by a number of periods.
* `Surface.IdealTriangulation.IsCutStructure.side_between_of_disjoint`: a piece disjoint from a
  returning piece, with one end on the side between the two ends of the returning piece, has
  its other end there too.
* `Surface.IdealTriangulation.exists_isInnermostReturn_of_isCutStructure`: a family of cut
  structures of a curve system with a returning piece has an innermost returning piece.
* `Surface.IdealTriangulation.IsCutStructure.exists_eq_of_not_hasNoReturn`: a curve with a cut
  structure and a returning piece has a piece of the cut structure which returns to its side.
* `Surface.IdealTriangulation.exists_isInnermostReturn`: an edge-transverse curve system of a
  smoothly triangulated surface one of whose curves has a returning piece has an innermost
  returning piece.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

/-! ### Pieces of a cut structure in the triangle -/

section Pieces

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- The characteristic map of a face is injective on each side of the triangle. -/
theorem eq_of_faceMap_eq_of_side {g : F} {k : Fin 3} {x x' : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) (hx' : (x' : Fin 3 → ℝ) (k + 2) = 0)
    (h : lam.faceMap g x = lam.faceMap g x') : x = x' := by
  have h1 : lam.IsSidePoint g k ((x : Fin 3 → ℝ) (k + 1)) (lam.faceMap g x') := ⟨x, hx, rfl, h⟩
  have h2 : lam.IsSidePoint g k ((x' : Fin 3 → ℝ) (k + 1)) (lam.faceMap g x') :=
    ⟨x', hx', rfl, rfl⟩
  refine Subtype.ext ?_
  rw [eq_sideAt x.2 hx, eq_sideAt x'.2 hx', h1.param_eq h2]

variable {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
  {y : ℤ → ℝ → Fin 3 → ℝ}

/-- Two pieces of a cut structure which lie in the same face and pass through the same point of
the triangle at the same time are the same piece. -/
theorem IsCutStructure.index_eq_of_lift_eq (h : lam.IsCutStructure γ m t f a b y) {j j' : ℤ}
    (hf : f j = f j') {s : ℝ} (hs : s ∈ Icc (t j) (t (j + 1)))
    (hs' : s ∈ Icc (t j') (t (j' + 1))) (he : y j s = y j' s) : j = j' := by
  have aux : ∀ j j' : ℤ, f j = f j' → j < j' → s ∈ Icc (t j) (t (j + 1)) →
      s ∈ Icc (t j') (t (j' + 1)) → y j s = y j' s → False := by
    intro j j' hf hlt hs hs' he
    have h1 : t (j + 1) ≤ t j' := h.strictMono.monotone (by omega)
    have h2 : s = t (j + 1) := le_antisymm hs.2 (h1.trans hs'.1)
    have h3 : t j' = t (j + 1) := le_antisymm (hs'.1.trans hs.2) h1
    obtain rfl : j' = j + 1 := h.strictMono.injective h3
    subst h2
    obtain ⟨hz, -⟩ := h.lift j (t (j + 1)) hs
    have e1 := h.stop j
    have e2 := h.start (j + 1)
    rw [← he] at e2
    exact h.side_ne j (Prod.ext hf (side_unique hz e1 e2))
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact (aux j j' hf hlt hs hs' he).elim
  · exact heq
  · exact (aux j' j hf.symm hgt hs' hs he.symm).elim

/-- Two pieces of a cut structure of a curve which is injective up to the period, lying in the
same face and with a common point in the triangle, differ by a number of periods. -/
theorem IsCutStructure.exists_eq_add_mul_of_lift_eq (h : lam.IsCutStructure γ m t f a b y)
    (hinj : ∀ s s', γ s = γ s' → ∃ K : ℤ, s' = s + K) {j j' : ℤ} (hf : f j = f j') {s s' : ℝ}
    (hs : s ∈ Icc (t j) (t (j + 1))) (hs' : s' ∈ Icc (t j') (t (j' + 1)))
    (he : y j s = y j' s') : ∃ K : ℤ, j' = j + K * m := by
  obtain ⟨hy, hys⟩ := h.lift j s hs
  obtain ⟨hy', hys'⟩ := h.lift j' s' hs'
  have hγ : γ s = γ s' := by
    rw [← hys, ← hys', hf]
    exact congrArg _ (Subtype.ext he)
  obtain ⟨K, hK⟩ := hinj _ _ hγ
  refine ⟨K, (h.index_eq_of_lift_eq (j := j + K * m) (s := s') ((h.f_add_mul j K).trans hf) ?_ hs'
    ?_).symm⟩
  · rw [show j + K * m + 1 = j + 1 + K * m by ring, h.t_add_mul, h.t_add_mul, hK]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [hK] at he ⊢
    rw [h.y_add_mul]
    exact he

/-- **A piece which starts between the ends of a returning piece returns between them.**  Let
the piece `j` of a cut structure return to its side, and let a piece `q` of a cut structure, in
the same triangle and disjoint from the first piece, have one of its two ends (at the time `τ₀`)
on this side strictly between the two ends of the piece `j`.  Then its other end (at the time
`τ₁`) lies on this side strictly between the two ends of the piece `j` as well. -/
theorem IsCutStructure.side_between_of_disjoint {γ' : ℝ → S} {m' : ℕ} {t' : ℤ → ℝ}
    {f' : ℤ → F} {a' b' : ℤ → Fin 3} {y' : ℤ → ℝ → Fin 3 → ℝ}
    (hc : lam.IsCutStructure γ m t f a b y) (hc' : lam.IsCutStructure γ' m' t' f' a' b' y')
    {j q : ℤ} (hj : a j = b j)
    (hdisj : ∀ s ∈ Icc (t j) (t (j + 1)), ∀ s' ∈ Icc (t' q) (t' (q + 1)), y j s ≠ y' q s')
    {τ₀ τ₁ : ℝ} (hτ : τ₀ = t' q ∧ τ₁ = t' (q + 1) ∨ τ₀ = t' (q + 1) ∧ τ₁ = t' q)
    (h0 : y' q τ₀ (a j + 2) = 0)
    (hlt : min (y j (t j) (a j + 1)) (y j (t (j + 1)) (a j + 1)) < y' q τ₀ (a j + 1))
    (hgt : y' q τ₀ (a j + 1) < max (y j (t j) (a j + 1)) (y j (t (j + 1)) (a j + 1))) :
    y' q τ₁ (a j + 2) = 0 ∧
      min (y j (t j) (a j + 1)) (y j (t (j + 1)) (a j + 1)) < y' q τ₁ (a j + 1) ∧
      y' q τ₁ (a j + 1) < max (y j (t j) (a j + 1)) (y j (t (j + 1)) (a j + 1)) := by
  by_contra hcon
  have htj : t j < t (j + 1) := hc.strictMono (lt_add_one j)
  have htq : t' q < t' (q + 1) := hc'.strictMono (lt_add_one q)
  -- the two pieces, parametrised by `[0, 1]`
  have hmγ : MapsTo (fun σ : ℝ => t j + σ * (t (j + 1) - t j)) (Icc 0 1)
      (Icc (t j) (t (j + 1))) := by
    intro σ hσ
    exact ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
  have hmδ : MapsTo (fun σ : ℝ => τ₀ + σ * (τ₁ - τ₀)) (Icc 0 1) (Icc (t' q) (t' (q + 1))) := by
    intro σ hσ
    rcases hτ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
    · exact ⟨by nlinarith [hσ.1, hσ.2], by nlinarith [hσ.1, hσ.2]⟩
  have hcont : ∀ c d : ℝ, Continuous fun σ : ℝ => c + σ * d := fun c d => by fun_prop
  have hd : ∃ i, y' q τ₁ i = 0 := by
    rcases hτ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨b' q + 2, hc'.stop q⟩
    · exact ⟨a' q + 2, hc'.start q⟩
  have hd' : y' q τ₁ (a j + 2) = 0 →
      y' q τ₁ (a j + 1) ≤ min (y j (t j) (a j + 1)) (y j (t (j + 1)) (a j + 1)) ∨
        max (y j (t j) (a j + 1)) (y j (t (j + 1)) (a j + 1)) ≤ y' q τ₁ (a j + 1) := by
    intro hz
    by_contra hcon'
    push Not at hcon'
    exact hcon ⟨hz, hcon'.1, hcon'.2⟩
  obtain ⟨s, hs, s', hs', he⟩ := stdSimplex.exists_eq_of_interlaced_side
    (γ := fun σ => y j (t j + σ * (t (j + 1) - t j))) (δ := fun σ => y' q (τ₀ + σ * (τ₁ - τ₀)))
    (k := a j)
    ((hc.contDiffOn j).continuousOn.comp (hcont _ _).continuousOn hmγ)
    ((hc'.contDiffOn q).continuousOn.comp (hcont _ _).continuousOn hmδ)
    (fun σ hσ => (hc.lift j _ (hmγ hσ)).1.1) (fun σ hσ => (hc'.lift q _ (hmδ hσ)).1.1)
    (by simpa using hc.start j) (by simpa [hj] using hc.stop j) (by simpa using h0)
    (by simpa using hlt) (by simpa using hgt) (by simpa using hd) (by simpa using hd')
  exact hdisj _ (hmγ hs) _ (hmδ hs') he

end Pieces

/-! ### The innermost returning piece -/

section Innermost

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}
  {lam : IdealTriangulation S F E}

/-- **An innermost returning piece, from a family of cut structures.**  Let `γ` be a curve
system which meets the edges in finitely many points, with a cut structure for every curve
which meets an edge.  If a piece of one of these cut structures returns to its side, then some
piece of one of them is an innermost returning piece. -/
theorem exists_isInnermostReturn_of_isCutStructure {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem γ) (hfin : ((⋃ i, range (γ i)) ∩ ⋃ e, lam.edgeSet e).Finite)
    {m : Fin n → ℕ} {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → F} {a b : Fin n → ℤ → Fin 3}
    {y : Fin n → ℤ → ℝ → Fin 3 → ℝ}
    (hc : ∀ i, (∃ s e, γ i s ∈ lam.edgeSet e) →
      lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    {i : Fin n} (hi : ∃ s e, γ i s ∈ lam.edgeSet e) {j : ℤ} (hj : a i j = b i j) :
    ∃ (i' : Fin n) (j' : ℤ),
      lam.IsInnermostReturn γ i' (m i') (t i') (f i') (a i') (b i') (y i') j' := by
  classical
  -- the points of the curves on the side of the piece `j` of `γ i` strictly between its ends
  set A : Fin n → ℤ → Set S := fun i j => {p | p ∈ ⋃ i', range (γ i') ∧ ∃ x : idealTriangle,
    (x : Fin 3 → ℝ) (a i j + 2) = 0 ∧
    min (y i j (t i j) (a i j + 1)) (y i j (t i (j + 1)) (a i j + 1)) <
      (x : Fin 3 → ℝ) (a i j + 1) ∧
    (x : Fin 3 → ℝ) (a i j + 1) <
      max (y i j (t i j) (a i j + 1)) (y i j (t i (j + 1)) (a i j + 1)) ∧
    lam.faceMap (f i j) x = p} with hA
  have hAfin : ∀ i j, (A i j).Finite := fun i j => hfin.subset (by
    rintro p ⟨hp, x, hx, -, -, rfl⟩
    exact ⟨hp, mem_iUnion.2 ⟨_, lam.faceMap_mem_edgeSet hx⟩⟩)
  -- induction on the number of these points
  induction' hN : (A i j).ncard using Nat.strong_induction_on with N ih generalizing i j
  have hci := hc i hi
  by_cases hne : (A i j).Nonempty
  swap
  · exact ⟨i, j, hci, hj, fun x hx hlt hgt hmem => hne ⟨_, hmem, x, hx, hlt, hgt, rfl⟩⟩
  obtain ⟨p₀, hp₀, x₀, hx₀, hlt₀, hgt₀, hxp⟩ := hne
  obtain ⟨i', s', hs'⟩ := mem_iUnion.1 hp₀
  have hedge : p₀ ∈ lam.edgeSet (lam.side (f i j) (a i j)) := hxp ▸ lam.faceMap_mem_edgeSet hx₀
  have hi'e : ∃ s e, γ i' s ∈ lam.edgeSet e := ⟨s', _, hs'.symm ▸ hedge⟩
  have hci' := hc i' hi'e
  obtain ⟨j', rfl⟩ := (hci'.mem_edgeSet_iff s').1 ⟨_, hs'.symm ▸ hedge⟩
  -- a piece of `γ i'` in the same triangle with an end at `x₀` has its other end on the side,
  -- strictly between the ends of the piece `j`
  have cross : ∀ (q : ℤ) (τ₀ τ₁ : ℝ),
      (τ₀ = t i' q ∧ τ₁ = t i' (q + 1) ∨ τ₀ = t i' (q + 1) ∧ τ₁ = t i' q) →
      f i' q = f i j → y i' q τ₀ = (x₀ : Fin 3 → ℝ) →
      y i' q τ₁ (a i j + 2) = 0 ∧
        min (y i j (t i j) (a i j + 1)) (y i j (t i (j + 1)) (a i j + 1)) <
          y i' q τ₁ (a i j + 1) ∧
        y i' q τ₁ (a i j + 1) <
          max (y i j (t i j) (a i j + 1)) (y i j (t i (j + 1)) (a i j + 1)) := by
    intro q τ₀ τ₁ hτ hfq h0
    refine hci.side_between_of_disjoint hci' hj ?_ hτ (by rw [h0]; exact hx₀)
      (by rw [h0]; exact hlt₀) (by rw [h0]; exact hgt₀)
    intro s hs s'' hs'' he
    obtain ⟨h1, e1⟩ := hci.lift j s hs
    obtain ⟨h2, e2⟩ := hci'.lift q s'' hs''
    have hγe : γ i s = γ i' s'' := by
      rw [← e1, ← e2, hfq]
      exact congrArg _ (Subtype.ext he)
    obtain ⟨hii, -⟩ := hγ.eq_imp i i' s s'' hγe
    subst hii
    obtain ⟨K, rfl⟩ := hci.exists_eq_add_mul_of_lift_eq
      (fun s s' h => (hγ.eq_imp i i s s' h).2) hfq.symm hs hs'' he
    have e3 : y i (j + K * m i) (t i (j + K * m i)) = y i j (t i j) := by
      rw [hci.t_add_mul, hci.y_add_mul]
    have e4 : y i (j + K * m i) (t i (j + K * m i + 1)) = y i j (t i (j + 1)) := by
      rw [show j + K * m i + 1 = j + 1 + K * m i by ring, hci.t_add_mul, hci.y_add_mul]
    rcases hτ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [← h0, e3] at hlt₀ hgt₀
      rcases min_lt_iff.1 hlt₀ with h | h <;> rcases lt_max_iff.1 hgt₀ with h' | h' <;> linarith
    · rw [← h0, e4] at hlt₀ hgt₀
      rcases min_lt_iff.1 hlt₀ with h | h <;> rcases lt_max_iff.1 hgt₀ with h' | h' <;> linarith
  -- the two sides of the edge at the cut point `γ i' (t i' j')`
  have hside := hci'.side_eq (j' - 1)
  have hsne := hci'.side_ne (j' - 1)
  rw [sub_add_cancel] at hside hsne
  have htm : t i' (j' - 1) < t i' j' := hci'.strictMono (by omega)
  have htp : t i' j' < t i' (j' + 1) := hci'.strictMono (by omega)
  obtain ⟨hzA, hzsA⟩ := hci'.lift j' (t i' j') ⟨le_rfl, htp.le⟩
  have hliftB := hci'.lift (j' - 1) (t i' j')
  have hstopB := hci'.stop (j' - 1)
  rw [sub_add_cancel] at hliftB hstopB
  obtain ⟨hzB, hzsB⟩ := hliftB ⟨htm.le, le_rfl⟩
  have hedge' : p₀ ∈ lam.edgeSet (lam.side (f i' j') (a i' j')) := by
    rw [← hs', ← hzsA]
    exact lam.faceMap_mem_edgeSet (hci'.start j')
  have hee : lam.side (f i j) (a i j) = lam.side (f i' j') (a i' j') := by
    by_contra hne
    exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne) hedge hedge'
  -- the piece of `γ i'` on the side of the piece `j`: a returning piece between its ends
  have key : ∃ q : ℤ, f i' q = f i j ∧ a i' q = a i j ∧ b i' q = a i j ∧
      min (y i j (t i j) (a i j + 1)) (y i j (t i (j + 1)) (a i j + 1)) <
        y i' q (t i' q) (a i j + 1) ∧
      y i' q (t i' q) (a i j + 1) <
        max (y i j (t i j) (a i j + 1)) (y i j (t i (j + 1)) (a i j + 1)) ∧
      min (y i j (t i j) (a i j + 1)) (y i j (t i (j + 1)) (a i j + 1)) <
        y i' q (t i' (q + 1)) (a i j + 1) ∧
      y i' q (t i' (q + 1)) (a i j + 1) <
        max (y i j (t i j) (a i j + 1)) (y i j (t i (j + 1)) (a i j + 1)) ∧
      ((x₀ : Fin 3 → ℝ) = y i' q (t i' q) ∨ (x₀ : Fin 3 → ℝ) = y i' q (t i' (q + 1))) := by
    rcases lam.side_le_two (f i j, a i j) (f i' (j' - 1), b i' (j' - 1)) (f i' j', a i' j')
      (hee.trans hside.symm) hside with h1 | h1 | h1
    · -- the piece `j' - 1` ends at `x₀`
      obtain ⟨hf1, hb1⟩ := Prod.mk.inj h1
      have hx0 : (x₀ : Fin 3 → ℝ) = y i' (j' - 1) (t i' j') :=
        congrArg Subtype.val (lam.eq_of_faceMap_eq_of_side (g := f i j) (k := a i j)
          (x' := ⟨_, hzB⟩) hx₀ (by rw [hb1]; exact hstopB) (by rw [hxp, ← hs', ← hzsB, hf1]))
      obtain ⟨hz1, hlt1, hgt1⟩ := cross (j' - 1) (t i' j') (t i' (j' - 1))
        (Or.inr ⟨by rw [sub_add_cancel], rfl⟩) hf1.symm hx0.symm
      obtain ⟨hz', -⟩ := hci'.lift (j' - 1) (t i' (j' - 1))
        ⟨le_rfl, (hci'.strictMono (lt_add_one _)).le⟩
      refine ⟨j' - 1, hf1.symm, side_unique hz' (hci'.start (j' - 1)) hz1, hb1.symm, hlt1, hgt1,
        ?_, ?_, Or.inr ?_⟩ <;> rw [sub_add_cancel, ← hx0]
      · exact hlt₀
      · exact hgt₀
    · exact absurd h1 hsne
    · -- the piece `j'` starts at `x₀`
      obtain ⟨hf1, ha1⟩ := Prod.mk.inj h1
      have hx0 : (x₀ : Fin 3 → ℝ) = y i' j' (t i' j') :=
        congrArg Subtype.val (lam.eq_of_faceMap_eq_of_side (g := f i j) (k := a i j)
          (x' := ⟨_, hzA⟩) hx₀ (by rw [ha1]; exact hci'.start j')
          (by rw [hxp, ← hs', ← hzsA, hf1]))
      obtain ⟨hz1, hlt1, hgt1⟩ := cross j' (t i' j') (t i' (j' + 1))
        (Or.inl ⟨rfl, rfl⟩) hf1.symm hx0.symm
      obtain ⟨hz', -⟩ := hci'.lift j' (t i' (j' + 1)) ⟨htp.le, le_rfl⟩
      exact ⟨j', hf1.symm, ha1.symm, side_unique hz' (hci'.stop j') hz1,
        by rw [← hx0]; exact hlt₀, by rw [← hx0]; exact hgt₀, hlt1, hgt1, Or.inl hx0⟩
  obtain ⟨q, hfq, haq, hbq, hl0, hg0, hl1, hg1, hx0⟩ := key
  -- this piece has fewer points between its ends
  have hsub : A i' q ⊂ A i j := by
    refine ⟨?_, fun hsub => ?_⟩
    · rintro p ⟨hp, x, hx, hlt, hgt, rfl⟩
      rw [haq] at hx hlt hgt
      exact ⟨hp, x, hx, (lt_min hl0 hl1).trans hlt, hgt.trans (max_lt hg0 hg1), by rw [hfq]⟩
    · obtain ⟨-, x, hx, hlt, hgt, hxe⟩ := hsub ⟨hp₀, x₀, hx₀, hlt₀, hgt₀, hxp⟩
      rw [haq] at hx hlt hgt
      rw [hfq] at hxe
      obtain rfl : x = x₀ := lam.eq_of_faceMap_eq_of_side hx hx₀ (hxe.trans hxp.symm)
      rcases hx0 with h | h <;> rw [h] at hlt hgt <;>
        rcases min_lt_iff.1 hlt with h1 | h1 <;> rcases lt_max_iff.1 hgt with h2 | h2 <;>
        linarith
  exact ih _ (hN ▸ Set.ncard_lt_ncard hsub (hAfin i j)) hi'e (haq.trans hbq.symm) rfl

end Innermost

/-! ### Returning pieces of a curve and of its cut structure -/

section Return

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- A closed curve with a cut structure which has a returning piece has a piece of the cut
structure which starts and ends on the same side of its face: a returning piece runs between
two consecutive cut times and is the lift of the piece between them. -/
theorem IsCutStructure.exists_eq_of_not_hasNoReturn (hc : lam.IsCutStructure γ m t f a b y)
    (hr : ¬ lam.HasNoReturn γ) : ∃ j, a j = b j := by
  unfold HasNoReturn at hr
  push Not at hr
  obtain ⟨g, k, z, t₁, t₂, h12, hz, hlift, hpos, hz1, hz2⟩ := hr
  -- the two ends of the path are consecutive cut times
  obtain ⟨hm1, hs1⟩ := hlift t₁ ⟨le_rfl, h12.le⟩
  obtain ⟨hm2, hs2⟩ := hlift t₂ ⟨h12.le, le_rfl⟩
  obtain ⟨j, rfl⟩ := (hc.mem_edgeSet_iff t₁).1 ⟨_, hs1 ▸ lam.faceMap_mem_edgeSet hz1⟩
  obtain ⟨j', rfl⟩ := (hc.mem_edgeSet_iff t₂).1 ⟨_, hs2 ▸ lam.faceMap_mem_edgeSet hz2⟩
  have hjj : j < j' := hc.strictMono.lt_iff_lt.1 h12
  obtain rfl : j' = j + 1 := by
    by_contra hne
    have hlt : j + 1 < j' := lt_of_le_of_ne (by omega) (Ne.symm hne)
    have hmem : t (j + 1) ∈ Ioo (t j) (t j') :=
      ⟨hc.strictMono (lt_add_one j), hc.strictMono hlt⟩
    obtain ⟨hm3, hs3⟩ := hlift _ (Ioo_subset_Icc_self hmem)
    obtain ⟨e, he⟩ := (hc.mem_edgeSet_iff (t (j + 1))).2 ⟨j + 1, rfl⟩
    exact lam.faceMap_notMem_edgeSet_of_pos (x := ⟨_, hm3⟩) (hpos _ hmem) e (hs3 ▸ he)
  -- the path is the lift of the piece `j`
  have heq : EqOn z (y j) (Ioo (t j) (t (j + 1))) := by
    intro s hs
    obtain ⟨hm3, hs3⟩ := hlift s (Ioo_subset_Icc_self hs)
    obtain ⟨hm4, hs4⟩ := hc.lift j s (Ioo_subset_Icc_self hs)
    exact congrArg Subtype.val (lam.eq_of_faceMap_eq_of_pos (x := ⟨_, hm3⟩) (x' := ⟨_, hm4⟩)
      (hpos s hs) (hs3.trans hs4.symm)).2
  have heq' : EqOn z (y j) (Icc (t j) (t (j + 1))) :=
    heq.of_subset_closure hz (hc.contDiffOn j).continuousOn Ioo_subset_Icc_self
      (by rw [closure_Ioo h12.ne])
  have e1 : y j (t j) (k + 2) = 0 := by
    rw [← heq' ⟨le_rfl, h12.le⟩]
    exact hz1
  have e2 : y j (t (j + 1)) (k + 2) = 0 := by
    rw [← heq' ⟨h12.le, le_rfl⟩]
    exact hz2
  obtain ⟨hm5, -⟩ := hc.lift j (t j) ⟨le_rfl, h12.le⟩
  obtain ⟨hm6, -⟩ := hc.lift j (t (j + 1)) ⟨h12.le, le_rfl⟩
  exact ⟨j, (side_unique hm5 (hc.start j) e1).trans (side_unique hm6 (hc.stop j) e2).symm⟩

end Return

section Final

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- **An innermost returning piece.**  If a curve of an edge-transverse curve system of a
smoothly triangulated surface has a returning piece, then some curve of the system has an
innermost returning piece: a piece of a cut structure which returns to its side, with no point
of the curves on this side strictly between its two ends. -/
theorem exists_isInnermostReturn {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    (ht : ∀ i, lam.IsEdgeTransverse (γ i)) {i : Fin n} (hr : ¬ lam.HasNoReturn (γ i)) :
    ∃ (i' : Fin n) (m : ℕ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3)
      (y : ℤ → ℝ → Fin 3 → ℝ) (j : ℤ), lam.IsInnermostReturn γ i' m t f a b y j := by
  -- a cut structure for every curve which meets an edge
  have key : ∀ i', ∃ (m : ℕ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3)
      (y : ℤ → ℝ → Fin 3 → ℝ),
      (∃ s e, γ i' s ∈ lam.edgeSet e) → lam.IsCutStructure (γ i') m t f a b y := by
    intro i'
    by_cases hi : ∃ s e, γ i' s ∈ lam.edgeSet e
    · obtain ⟨m, t, f, a, b, y, hc⟩ :=
        (ht i').exists_isCutStructure h (hγ.contMDiff i') (hγ.periodic i') hi
      exact ⟨m, t, f, a, b, y, fun _ => hc⟩
    · obtain ⟨f₀, -⟩ := lam.exists_faceMap_eq (γ i' 0)
      exact ⟨0, fun _ => 0, fun _ => f₀, fun _ => 0, fun _ => 0, fun _ _ => 0,
        fun h => absurd h hi⟩
  choose m t f a b y hc using key
  -- the curve `γ i` meets an edge and has a returning piece
  have hi : ∃ s e, γ i s ∈ lam.edgeSet e := by
    unfold HasNoReturn at hr
    push Not at hr
    obtain ⟨g, k, z, t₁, t₂, h12, -, hz, -, hz1, -⟩ := hr
    obtain ⟨hz', hzs⟩ := hz t₁ ⟨le_rfl, h12.le⟩
    exact ⟨t₁, _, hzs ▸ lam.faceMap_mem_edgeSet hz1⟩
  obtain ⟨j, hj⟩ := (hc i hi).exists_eq_of_not_hasNoReturn hr
  obtain ⟨i', j', hI⟩ := exists_isInnermostReturn_of_isCutStructure hγ
    (finite_iUnion_range_inter_iUnion_edgeSet hγ ht) hc hi hj
  exact ⟨i', _, _, _, _, _, _, j', hI⟩

end Final

end IdealTriangulation

end Surface
