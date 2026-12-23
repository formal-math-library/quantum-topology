/-
The two-form in logarithms of lambda lengths does not depend on the triangulation.
-/
import Canon.Lemmas.FareySet.Holonomy
import Canon.Lemmas.FareySet.FlipSurface
import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Lemmas.Teichmuller.Penner.WPFoot

/-!
# The two-form of a triangulation is invariant under diagonal exchanges

Vectors are attached to the cusps and vary by given infinitesimal motions; the variation of an
edge is the logarithmic variation of the determinant of its two vectors.  The sum over the faces
of the cyclic wedge of the variations of their sides is unchanged by a diagonal exchange, by the
Plücker relation of the four vectors of the square, and hence it is the same for any two
triangulations of one Farey set.
-/

namespace Teichmuller.Penner

open Matrix

variable {K : Type*} [Field K] {F F' ι : Type*} [Fintype F] [Fintype F']

/-- The two-form of faces with sides `side`, listed in positive order, on two variations. -/
def sideForm (side : F → Fin 3 → ι) (X Y : ι → K) : K :=
  ∑ f, ∑ k : Fin 3, (X (side f k) * Y (side f (k + 1)) - Y (side f k) * X (side f (k + 1)))

/-- The two-form only sees the cyclically ordered sides. -/
theorem sideForm_eq_of_sideEquiv {side : F → Fin 3 → ι} {side' : F' → Fin 3 → ι}
    (ε : F × Fin 3 ≃ F' × Fin 3) (hrot : ∀ c, ε (c.1, c.2 + 1) = ((ε c).1, (ε c).2 + 1))
    (hside : ∀ c, side' (ε c).1 (ε c).2 = side c.1 c.2) (X Y : ι → K) :
    sideForm side' X Y = sideForm side X Y := by
  simp only [sideForm]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← ε.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := hside (c.1, c.2 + 1)
  rw [hrot c] at h
  simp only [hside c] at h ⊢
  rw [h]

/-- The differentiated Plücker relation: the two diagonals of a square against its sides. -/
theorem dlogDet_ptolemy {a b c d δa δb δc δd : Fin 2 → K} (hac : det (of ![a, c]) ≠ 0)
    (hbd : det (of ![b, d]) ≠ 0) (hab : det (of ![a, b]) ≠ 0) (hbc : det (of ![b, c]) ≠ 0)
    (hcd : det (of ![c, d]) ≠ 0) (hda : det (of ![d, a]) ≠ 0) :
    dlogDet b d δb δd + dlogDet a c δa δc =
      -(det (of ![d, a]) * det (of ![b, c])) / (det (of ![a, c]) * det (of ![b, d])) *
          (dlogDet d a δd δa + dlogDet b c δb δc) +
        (1 - -(det (of ![d, a]) * det (of ![b, c])) / (det (of ![a, c]) * det (of ![b, d]))) *
          (dlogDet a b δa δb + dlogDet c d δc δd) := by
  simp only [dlogDet]
  field_simp
  simp only [det_pair]
  ring

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E}

open FareySet FareySet.IdealTriangulation

/-- The variations of the edges read from moving vectors at the cusps. -/
def IsEdgeVariation (T : FareySet.IdealTriangulation G p cusp ι) (u δu : C → Fin 2 → K)
    (X : ι → K) : Prop :=
  ∀ a b i, T.label s(a, b) = some i → X i = dlogDet (u a) (u b) (δu a) (δu b)

/-- A diagonal exchange keeps the two-form. -/
theorem sideForm_eq_of_isFlip {T T' : FareySet.IdealTriangulation G p cusp ι} {i : ι}
    (hf : T.IsFlip T' i) {side : F → Fin 3 → ι} {side' : F' → Fin 3 → ι}
    (h : LiesOver G T.label side) (h' : LiesOver G T'.label side') {u δu δu' : C → Fin 2 → K}
    (hu : ∀ a b, a ≠ b → det (of ![u a, u b]) ≠ 0) {X Y X' Y' : ι → K}
    (hX : IsEdgeVariation T u δu X) (hY : IsEdgeVariation T u δu' Y)
    (hX' : IsEdgeVariation T' u δu X') (hY' : IsEdgeVariation T' u δu' Y') :
    sideForm side' X' Y' = sideForm side X Y := by
  have := T.isFareyAction
  obtain ⟨a, b, c, d, hsq, hlab⟩ := hf.exists_isFlippableSquare
  obtain ⟨n, T₀, π, h1, h2, h3, h4, -⟩ := T.exists_surface
  obtain ⟨T₀', π', hne, hside, hex, c1, c2, c3, c4⟩ :=
    hsq.exists_corner_map_flipLabel T₀ π h1 h2 h3 h4
  rw [← hlab] at c1 c2 c3 c4
  obtain ⟨ε, hrot, hε⟩ := h.exists_sideEquiv (side' := T₀.side) ⟨π, h1, h2, h3, h4⟩
  obtain ⟨ε', hrot', hε'⟩ := h'.exists_sideEquiv (side' := T₀'.side) ⟨π', c1, c2, c3, c4⟩
  rw [← sideForm_eq_of_sideEquiv ε hrot hε, ← sideForm_eq_of_sideEquiv ε' hrot' hε']
  obtain ⟨⟨s₁, s₂, eab, ebc, ecd, eda, ebd⟩, hk, n1, n2, n3, n4⟩ := hsq
  -- the corners of the two old faces
  have k₁ : IsCorner T.label b d a :=
    ⟨sbtw_cyclic_left (by
      obtain ⟨O, hbot, hO⟩ := exists_linearOrder_sbtw a
      have := hbot b; have := hbot c; have := hbot d
      simp only [hO] at *
      grind), ebd, eda, eab⟩
  have k₂ : IsCorner T.label d b c :=
    ⟨by
      obtain ⟨O, hbot, hO⟩ := exists_linearOrder_sbtw a
      have := hbot b; have := hbot c; have := hbot d
      simp only [hO] at *
      grind, T.isEdge_comm.1 ebd, ebc, ecd⟩
  have r₁ : ∀ {v x y : C}, IsCorner T.label v x y → IsCorner T.label x y v :=
    fun ⟨o, p, q, r⟩ => ⟨sbtw_cyclic_left o, q, r, p⟩
  set f₁ := (π (b, d, a)).1
  set f₂ := (π (d, b, c)).1
  set k := (π (b, d, a)).2
  set l := (π (d, b, c)).2
  have hrot3' : ∀ j : Fin 3, j + 1 + 1 = j + 2 ∧ j + 2 + 1 = j := by decide
  have p₁ : π (d, a, b) = (f₁, k + 1) := h2 _ _ _ k₁
  have p₁' : π (a, b, d) = (f₁, k + 2) := by
    rw [h2 _ _ _ (r₁ k₁), p₁, Prod.mk.injEq]
    exact ⟨rfl, (hrot3' _).1⟩
  have p₂ : π (b, c, d) = (f₂, l + 1) := h2 _ _ _ k₂
  have p₂' : π (c, d, b) = (f₂, l + 2) := by
    rw [h2 _ _ _ (r₁ k₂), p₂, Prod.mk.injEq]
    exact ⟨rfl, (hrot3' _).1⟩
  have l₁ := h1 _ _ _ (r₁ k₁)
  have l₁' := h1 _ _ _ (r₁ (r₁ k₁))
  have l₂ := h1 _ _ _ (r₁ k₂)
  have l₂' := h1 _ _ _ (r₁ (r₁ k₂))
  have l₀ := h1 _ _ _ k₂
  rw [p₁] at l₁; rw [p₁'] at l₁'; rw [p₂] at l₂; rw [p₂'] at l₂'
  simp only at l₁ l₁' l₂ l₂'
  have hki : T₀.side f₁ k = i := hside
  have hli : T₀.side f₂ l = i := by rw [← hex.2.1]; exact hki
  -- the new variations agree with the old ones away from the flipped edge
  have hkeep : ∀ (e : Sym2 C) j, T.label e = some j → j ≠ i → T'.label e = some j := fun e j he hj =>
    (hf.2 e j hj).1 he
  have hsame : ∀ j, j ≠ i → X' j = X j ∧ Y' j = Y j := fun j hj => by
    obtain ⟨e, he⟩ := T.exists_label_eq j
    induction e using Sym2.ind with
    | h x y =>
      exact ⟨by rw [hX' x y j (hkeep _ j he hj), hX x y j he],
        by rw [hY' x y j (hkeep _ j he hj), hY x y j he]⟩
  have hnew : T'.label s(a, c) = some i := by
    rw [hlab]
    exact flipLabel_of_exists ⟨1, by rw [one_smul, one_smul]⟩
  have na : T₀.side f₁ (k + 1) ≠ i := fun e => n4 (e ▸ l₁)
  have nb : T₀.side f₁ (k + 2) ≠ i := fun e => n1 (e ▸ l₁')
  have nc : T₀.side f₂ (l + 1) ≠ i := fun e => n2 (e ▸ l₂)
  have nd : T₀.side f₂ (l + 2) ≠ i := fun e => n3 (e ▸ l₂')
  have hbd' : b ≠ d := ebd.ne
  have hac : a ≠ c := by
    obtain ⟨O, hbot, hO⟩ := exists_linearOrder_sbtw a
    simp only [hO] at s₁
    have := hbot b; have := hbot c
    grind
  have hs := dlogDet_ptolemy (δa := δu a) (δb := δu b) (δc := δu c) (δd := δu d)
    (hu _ _ hac) (hu _ _ hbd') (hu _ _ eab.ne) (hu _ _ ebc.ne) (hu _ _ ecd.ne) (hu _ _ eda.ne)
  have hs' := dlogDet_ptolemy (δa := δu' a) (δb := δu' b) (δc := δu' c) (δd := δu' d)
    (hu _ _ hac) (hu _ _ hbd') (hu _ _ eab.ne) (hu _ _ ebc.ne) (hu _ _ ecd.ne) (hu _ _ eda.ne)
  rw [← hX d a _ l₁, ← hX a b _ l₁', ← hX b c _ l₂, ← hX c d _ l₂', ← hX b d i hk,
    ← hX' a c i hnew] at hs
  rw [← hY d a _ l₁, ← hY a b _ l₁', ← hY b c _ l₂, ← hY c d _ l₂', ← hY b d i hk,
    ← hY' a c i hnew] at hs'
  -- compare face by face
  have hrot3 := hrot3'
  have hsum : ∀ (g : Fin 3 → K) (j : Fin 3), ∑ t, g t = g j + g (j + 1) + g (j + 2) := fun g j => by
    fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
  have key : ∀ (x y : ι → K) (sd : Fin n → Fin 3 → ι),
      sideForm sd x y = ∑ f ∈ Finset.univ \ {f₁, f₂}, ∑ t : Fin 3,
        (x (sd f t) * y (sd f (t + 1)) - y (sd f t) * x (sd f (t + 1))) +
      ((∑ t : Fin 3, (x (sd f₁ t) * y (sd f₁ (t + 1)) - y (sd f₁ t) * x (sd f₁ (t + 1)))) +
        ∑ t : Fin 3, (x (sd f₂ t) * y (sd f₂ (t + 1)) - y (sd f₂ t) * x (sd f₂ (t + 1)))) :=
    fun x y sd => by
      rw [sideForm, ← Finset.sum_pair (f := fun f => ∑ t : Fin 3,
        (x (sd f t) * y (sd f (t + 1)) - y (sd f t) * x (sd f (t + 1)))) hne,
        Finset.sum_sdiff (Finset.subset_univ _)]
  rw [key, key]
  congr 1
  · refine Finset.sum_congr rfl fun f hf' => Finset.sum_congr rfl fun t _ => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hf'
    have hold : ∀ t, T₀'.side f t = T₀.side f t := fun t => by
      rw [hex.2.2.1]
      simp [Surface.flipSide, hne, hf'.2.1, hf'.2.2]
    have hjne : ∀ t, T₀.side f t ≠ i := fun t e => by
      rcases T₀.side_le_two (f, t) (f₁, k) (f₂, l) (e.trans hki.symm) (hki.trans hli.symm) with
        e' | e' | e'
      · exact hf'.2.1 (congrArg Prod.fst e')
      · exact hne (congrArg Prod.fst e')
      · exact hf'.2.2 (congrArg Prod.fst e')
    rw [hold, hold, (hsame _ (hjne _)).1, (hsame _ (hjne _)).1, (hsame _ (hjne _)).2,
      (hsame _ (hjne _)).2]
  · rw [hsum _ k, hsum _ l, hsum _ k, hsum _ l]
    simp only [(hrot3 k).1, (hrot3 k).2, (hrot3 l).1, (hrot3 l).2]
    have hne' : f₂ ≠ f₁ := Ne.symm hne
    have n12 : ∀ j : Fin 3, j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 2 ≠ j + 1 := by decide
    have e0 : T₀'.side f₁ k = i ∧ T₀'.side f₁ (k + 1) = T₀.side f₁ (k + 2) ∧
        T₀'.side f₁ (k + 2) = T₀.side f₂ (l + 1) ∧ T₀'.side f₂ l = i ∧
        T₀'.side f₂ (l + 1) = T₀.side f₂ (l + 2) ∧ T₀'.side f₂ (l + 2) = T₀.side f₁ (k + 1) := by
      rw [hex.2.2.1]
      simp [Surface.flipSide, hne, hne', (n12 k).1, (n12 k).2.1, (n12 k).2.2, (n12 l).1,
        (n12 l).2.1, (n12 l).2.2, hki, hli]
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := e0
    rw [q1, q2, q3, q4, q5, q6, hki, hli, (hsame _ na).1, (hsame _ na).2, (hsame _ nb).1,
      (hsame _ nb).2, (hsame _ nc).1, (hsame _ nc).2, (hsame _ nd).1, (hsame _ nd).2]
    let ω : (K × K) →ₗ[K] (K × K) →ₗ[K] K := LinearMap.mk₂ K (fun p q => p.1 * q.2 - p.2 * q.1)
      (fun p p' q => by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun r p q => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (fun p q q' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun r p q => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    have hω : ∀ v, ω v v = 0 := fun v => by simp [ω]; ring
    have hfl := flip_twoForm hω
      (-(det (of ![u d, u a]) * det (of ![u b, u c])) / (det (of ![u a, u c]) * det (of ![u b, u d])))
      (a := (X (T₀.side f₁ (k + 1)), Y (T₀.side f₁ (k + 1))))
      (b := (X (T₀.side f₁ (k + 2)), Y (T₀.side f₁ (k + 2))))
      (c := (X (T₀.side f₂ (l + 1)), Y (T₀.side f₂ (l + 1))))
      (d := (X (T₀.side f₂ (l + 2)), Y (T₀.side f₂ (l + 2))))
      (e := (X i, Y i)) (e' := (X' i, Y' i))
      (Prod.ext (by simpa using hs) (by simpa using hs'))
    simp [ω] at hfl
    linear_combination hfl

/-- Every triangulation has variations, as soon as they agree on translates. -/
theorem exists_isEdgeVariation (T : FareySet.IdealTriangulation G p cusp ι) {u δu : C → Fin 2 → K}
    (hinv : ∀ (g : G) a b, dlogDet (u (g • a)) (u (g • b)) (δu (g • a)) (δu (g • b)) =
      dlogDet (u a) (u b) (δu a) (δu b)) :
    ∃ X, IsEdgeVariation T u δu X := by
  choose s hs using T.exists_label_eq
  refine ⟨fun i => Sym2.lift ⟨fun a b => dlogDet (u a) (u b) (δu a) (δu b), fun a b => ?_⟩ (s i),
    fun a b i h => ?_⟩
  · simp only [dlogDet, det_pair]
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  · obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i h (hs i)
    show Sym2.lift _ (s i) = _
    rw [← hg, Sym2.map_mk, Sym2.lift_mk]
    exact hinv g a b

/-- The two-form is the same for any two triangulations of one Farey set. -/
theorem sideForm_eq_of_liesOver {T T₁ : FareySet.IdealTriangulation G p cusp ι}
    {side : F → Fin 3 → ι} {side' : F' → Fin 3 → ι}
    (h : LiesOver G T.label side) (h' : LiesOver G T₁.label side') {u δu δu' : C → Fin 2 → K}
    (hu : ∀ a b, a ≠ b → det (of ![u a, u b]) ≠ 0)
    (hinv : ∀ (g : G) a b, dlogDet (u (g • a)) (u (g • b)) (δu (g • a)) (δu (g • b)) =
      dlogDet (u a) (u b) (δu a) (δu b))
    (hinv' : ∀ (g : G) a b, dlogDet (u (g • a)) (u (g • b)) (δu' (g • a)) (δu' (g • b)) =
      dlogDet (u a) (u b) (δu' a) (δu' b))
    {X Y X₁ Y₁ : ι → K} (hX : IsEdgeVariation T u δu X) (hY : IsEdgeVariation T u δu' Y)
    (hX₁ : IsEdgeVariation T₁ u δu X₁) (hY₁ : IsEdgeVariation T₁ u δu' Y₁) :
    sideForm side' X₁ Y₁ = sideForm side X Y := by
  have := T.isFareyAction
  have : Finite ι := by
    obtain ⟨n, T₀, -⟩ := T.exists_liesOver
    exact Finite.of_surjective (fun c : Fin n × Fin 3 => T₀.side c.1 c.2) fun i => by
      obtain ⟨f, k, hfk⟩ := T₀.side_surjective i
      exact ⟨(f, k), hfk⟩
  obtain ⟨α, hα⟩ := exists_reflTransGen_isFlip T T₁
  have main : ∀ U : FareySet.IdealTriangulation G p cusp ι,
      Relation.ReflTransGen (fun A B : FareySet.IdealTriangulation G p cusp ι => ∃ i, A.IsFlip B i)
        T U → ∀ (n : ℕ) (sU : Fin n → Fin 3 → ι), LiesOver G U.label sU → ∀ XU YU : ι → K,
          IsEdgeVariation U u δu XU → IsEdgeVariation U u δu' YU →
          sideForm sU XU YU = sideForm side X Y := by
    intro U hU
    induction hU with
    | refl =>
      intro n sU hsU XU YU hXU hYU
      obtain ⟨ε, hrot, hε⟩ := h.exists_sideEquiv hsU
      have e₁ : ∀ i, XU i = X i ∧ YU i = Y i := fun i => by
        obtain ⟨e, he⟩ := T.exists_label_eq i
        induction e using Sym2.ind with
        | h a b => exact ⟨by rw [hXU a b i he, hX a b i he], by rw [hYU a b i he, hY a b i he]⟩
      rw [sideForm_eq_of_sideEquiv ε hrot hε, funext fun i => (e₁ i).1, funext fun i => (e₁ i).2]
    | @tail A B _ hAB ih =>
      intro n sB hsB XB YB hXB hYB
      obtain ⟨i, hi⟩ := hAB
      obtain ⟨m, A₀, hA₀⟩ := A.exists_liesOver
      obtain ⟨XA, hXA⟩ := exists_isEdgeVariation A hinv
      obtain ⟨YA, hYA⟩ := exists_isEdgeVariation A hinv'
      rw [sideForm_eq_of_isFlip hi hA₀ hsB hu hXA hYA hXB hYB, ih m A₀.side hA₀ XA YA hXA hYA]
  obtain ⟨n, T₂, hT₂⟩ := (T₁.reindex α).exists_liesOver
  have hren : LiesOver G (T₁.reindex α).label (fun f k => α.symm (side' f k)) := by
    obtain ⟨π, h1, h2, h3, h4⟩ := h'
    have hcor : ∀ v x y : C, IsCorner (T₁.reindex α).label v x y ↔ IsCorner T₁.label v x y :=
      fun v x y => by
        have hl : ∀ e, (T₁.reindex α).label e = (T₁.label e).map α.symm := fun _ => rfl
        simp only [IsCorner, hl, Option.isSome_map]
    simp only [LiesOver, hcor]
    refine ⟨π, fun v x y hc => ?_, h2, h3, h4⟩
    show (T₁.label s(v, x)).map α.symm = _
    rw [h1 v x y hc]
    rfl
  have hvar : ∀ {δ : C → Fin 2 → K} {Z : ι → K}, IsEdgeVariation T₁ u δ Z →
      IsEdgeVariation (T₁.reindex α) u δ (Z ∘ α) := fun hZ a b i hi =>
    hZ a b (α i) (by
      change (T₁.label s(a, b)).map α.symm = some i at hi
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hi
      simpa using hj)
  obtain ⟨ε, hrot, hε⟩ := hren.exists_sideEquiv hT₂
  rw [← main _ hα n T₂.side hT₂ _ _ (hvar hX₁) (hvar hY₁), sideForm_eq_of_sideEquiv (side := fun f k => α.symm (side' f k)) ε hrot hε]
  simp [sideForm]

end Teichmuller.Penner
