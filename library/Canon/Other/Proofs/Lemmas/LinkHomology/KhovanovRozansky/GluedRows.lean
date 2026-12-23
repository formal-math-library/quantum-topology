import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluingKoszul
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.PairOperators
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Relabelling

/-!
# The resolutions of two marked diagrams glued into a third

A marked diagram is glued from two if its crossings are those of the first followed by those of
the second, its marks are the marks of both and those of the joins, and its variables and arcs are
those of both after the substitutions at the joins. Then each of its resolutions is the glued
factorization of the resolutions of the two, compatibly with the maps at the crossings.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization GradedFreeModule

/-- Relabelling is semilinear over the renaming of the ring. -/
lemma relabel_smul_eq {A R R' : Type*} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R]
    [Algebra A R'] {m m' : ℕ} (φ : R ≃ₐ[A] R') (e : Fin m ≃ Fin m') (r : R)
    (v : Finset (Fin m) → R) : relabel φ e (r • v) = φ r • relabel φ e v := by
  funext T
  show orderSign e _ * φ (r * v _) = φ r * (orderSign e _ * φ (v _))
  rw [map_mul]
  ring

/-- Shifting by no parity does not change the sign of the parity. -/
lemma parityTwist_shift_zero {τ : Type} {n : ℕ} {u : MvPolynomial τ ℚ}
    (M : MatrixFactorization n u) {p : ZMod 2} (hp : p = 0) (q : ℤ) (v : M.Carrier) :
    (M.shift p q).parityTwist v = M.parityTwist v := by
  refine M.basis.repr.injective (Finsupp.ext fun i => ?_)
  refine ((M.shift p q).repr_parityTwist v i).trans (Eq.trans ?_ (M.repr_parityTwist v i).symm)
  show (-1) ^ (M.parity i + p).val * M.basis.repr v i = _
  rw [hp, add_zero]

namespace Gluing

variable {n : ℕ} {σ₁ σ₂ ι ι₁ ι₂ σ : Type} {w₁ : MvPolynomial σ₁ ℚ} {w₂ : MvPolynomial σ₂ ℚ}
  {w : MvPolynomial σ ℚ} (Φ : Data n ι w₁ w₂ w) {m₁ m₂ : ℕ}

/-- A one-row operator at a row of the first factor on a product of vectors. -/
lemma koszulTerm_castAdd_productVec (x y : MvPolynomial ι₁ (MvPolynomial σ₁ ℚ)) (i : Fin m₁)
    (v₁ : Finset (Fin m₁) → MvPolynomial ι₁ (MvPolynomial σ₁ ℚ))
    (v₂ : Finset (Fin m₂) → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)) :
    koszulTerm (fun _ => extendLeft (ι₂ := ι₂) Φ x) (fun _ => extendLeft (ι₂ := ι₂) Φ y)
        (Fin.castAdd m₂ i) (productVec Φ v₁ v₂) =
      productVec Φ (koszulTerm (fun _ => x) (fun _ => y) i v₁) fun S => (-1) ^ S.card * v₂ S := by
  funext T
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, koszulSign, card_filter_castAdd_lt,
    leftPart_symmDiff_castAdd, rightPart_symmDiff_castAdd, productVec, map_mul, map_pow, map_neg,
    map_one, mem_leftPart, pow_add]
  split_ifs <;> ring

/-- A one-row operator at a row of the second factor on a product of vectors. -/
lemma koszulTerm_natAdd_productVec (x y : MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)) (i : Fin m₂)
    (v₁ : Finset (Fin m₁) → MvPolynomial ι₁ (MvPolynomial σ₁ ℚ))
    (v₂ : Finset (Fin m₂) → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)) :
    koszulTerm (fun _ => extendRight (ι₁ := ι₁) Φ x) (fun _ => extendRight (ι₁ := ι₁) Φ y)
        (Fin.natAdd m₁ i) (productVec Φ v₁ v₂) =
      productVec Φ v₁ (koszulTerm (fun _ => x) (fun _ => y) i v₂) := by
  funext T
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, koszulSign, card_filter_natAdd_lt,
    leftPart_symmDiff_natAdd, rightPart_symmDiff_natAdd, productVec, map_mul, map_pow, map_neg,
    map_one, mem_rightPart]
  split_ifs <;> ring

lemma glue_differential_apply (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂)
    (v : (glue Φ M M').Carrier) :
    (glue Φ M M').differential v = glueDifferential Φ M M' v :=
  rfl

/-- Gluing factorizations shifted by no parity gives the same differential. -/
lemma glueDifferential_shift (M : MatrixFactorization n w₁) (M' : MatrixFactorization n w₂)
    {p : ZMod 2} (hp : p = 0) (q : ℤ) {p' : ZMod 2} (hp' : p' = 0) (q' : ℤ) :
    glueDifferential Φ (M.shift p q) (M'.shift p' q') = glueDifferential Φ M M' := by
  have h₁ : (M.shift p q).differential = M.differential :=
    (shift_differential _ _ _).trans (if_pos hp)
  have h₂ : (M'.shift p' q').differential = M'.differential :=
    (shift_differential _ _ _).trans (if_pos hp')
  have h₃ : (M'.shift p' q').parityTwist = M'.parityTwist :=
    LinearMap.ext fun u => parityTwist_shift_zero M' hp' q' u
  show tensorMap _ _ (M.shift p q).differential (M'.shift p' q').parityTwist +
    tensorMap _ _ LinearMap.id (M'.shift p' q').differential = _
  rw [h₁, h₂, h₃]
  rfl

lemma productVec_smul_left (r : MvPolynomial ι₁ (MvPolynomial σ₁ ℚ))
    (v₁ : Finset (Fin m₁) → MvPolynomial ι₁ (MvPolynomial σ₁ ℚ))
    (v₂ : Finset (Fin m₂) → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)) :
    productVec Φ (r • v₁) v₂ = extendLeft (ι₂ := ι₂) Φ r • productVec Φ v₁ v₂ :=
  funext fun T => by simp [productVec, mul_assoc]

lemma productVec_smul_right (r : MvPolynomial ι₂ (MvPolynomial σ₂ ℚ))
    (v₁ : Finset (Fin m₁) → MvPolynomial ι₁ (MvPolynomial σ₁ ℚ))
    (v₂ : Finset (Fin m₂) → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)) :
    productVec Φ v₁ (r • v₂) = extendRight (ι₁ := ι₁) Φ r • productVec Φ v₁ v₂ :=
  funext fun T => by simp [productVec]; ring

end Gluing

open Marking Gluing

variable {b₁ b₂ b : ℕ} {D₁ : VirtualTangleDiagram b₁} {D₂ : VirtualTangleDiagram b₂}
  {D : VirtualTangleDiagram b} {ι : Type}

/-- A point of one of two glued diagrams as one of the glued diagram: the joins are substituted
for the boundary points. -/
def gluedPoint {τ ν κ σ : Type} (f : τ → MvPolynomial ι (MvPolynomial σ ℚ)) (j : ι → κ)
    (g : ν → κ) : MvPolynomial ν (MvPolynomial τ ℚ) →+* MvPolynomial κ (MvPolynomial σ ℚ) :=
  eval₂Hom (subst fun i => rename j (f i)) fun i => X (g i)

/-- The marking `μ` is glued from `μ₁` and `μ₂`, of which none has a free circle without marks:
the crossings of the first come first, the marks are those of both and the joins in `ι`, and
corners and arcs are those of both after the substitutions. -/
structure GluedMarking (ι : Type) (μ₁ : Marking D₁) (μ₂ : Marking D₂) (μ : Marking D) where
  /-- The substitution for the boundary points of the first. -/
  left : Fin b₁ → MvPolynomial ι (MvPolynomial (Fin b) ℚ)
  /-- The substitution for the boundary points of the second. -/
  right : Fin b₂ → MvPolynomial ι (MvPolynomial (Fin b) ℚ)
  left_degree : ∀ i, HasTotalDegree (left i) 2
  right_degree : ∀ i, HasTotalDegree (right i) 2
  numCrossings_eq : D₁.numCrossings + D₂.numCrossings = D.numCrossings
  isPositive_eq : ∀ c, D.isPositive (finCongr numCrossings_eq c) =
    Fin.append D₁.isPositive D₂.isPositive c
  /-- The joins and the marks of both as the marks of the glued diagram. -/
  mark : ι ⊕ μ₁.InternalMark ⊕ μ₂.InternalMark ≃ μ.InternalMark
  markless : IsEmpty μ.MarklessCircle
  markless_left : IsEmpty μ₁.MarklessCircle
  markless_right : IsEmpty μ₂.MarklessCircle
  corner_left : ∀ c k, μ.cornerVariable (finCongr numCrossings_eq (Fin.castAdd _ c)) k =
    gluedPoint left (mark ∘ Sum.inl) (mark ∘ Sum.inr ∘ Sum.inl) (μ₁.cornerVariable c k)
  corner_right : ∀ c k, μ.cornerVariable (finCongr numCrossings_eq (Fin.natAdd _ c)) k =
    gluedPoint right (mark ∘ Sum.inl) (mark ∘ Sum.inr ∘ Sum.inr) (μ₂.cornerVariable c k)
  arcs_perm :
    ((μ₁.arcs.map (Prod.map (gluedPoint left (mark ∘ Sum.inl) (mark ∘ Sum.inr ∘ Sum.inl))
        (gluedPoint left (mark ∘ Sum.inl) (mark ∘ Sum.inr ∘ Sum.inl)))) ++
      μ₂.arcs.map (Prod.map (gluedPoint right (mark ∘ Sum.inl) (mark ∘ Sum.inr ∘ Sum.inr))
        (gluedPoint right (mark ∘ Sum.inl) (mark ∘ Sum.inr ∘ Sum.inr)))).Perm μ.arcs

namespace GluedMarking

variable {μ₁ : Marking D₁} {μ₂ : Marking D₂} {μ : Marking D} (G : GluedMarking ι μ₁ μ₂ μ)

/-- The points of the first diagram in the glued one. -/
abbrev leftPoint : μ₁.Ring →+* μ.Ring :=
  gluedPoint G.left (G.mark ∘ Sum.inl) (G.mark ∘ Sum.inr ∘ Sum.inl)

/-- The points of the second diagram in the glued one. -/
abbrev rightPoint : μ₂.Ring →+* μ.Ring :=
  gluedPoint G.right (G.mark ∘ Sum.inl) (G.mark ∘ Sum.inr ∘ Sum.inr)

/-- A crossing of the first diagram in the glued one. -/
abbrev leftCrossing (c : Fin D₁.numCrossings) : Fin D.numCrossings :=
  finCongr G.numCrossings_eq (Fin.castAdd _ c)

/-- A crossing of the second diagram in the glued one. -/
abbrev rightCrossing (c : Fin D₂.numCrossings) : Fin D.numCrossings :=
  finCongr G.numCrossings_eq (Fin.natAdd _ c)

/-- The matching of the crossing rows. -/
def pairRowEquiv :
    Fin (D₁.numCrossings * 2) ⊕ Fin (D₂.numCrossings * 2) ≃ Fin (D.numCrossings * 2) :=
  (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans
    ((Equiv.sumProdDistrib _ _ _).symm.trans
      (((finSumFinEquiv.trans (finCongr G.numCrossings_eq)).prodCongr (Equiv.refl _)).trans
        finProdFinEquiv))

/-- The matching of the arcs. -/
def arcEquiv : Fin μ₁.arcs.length ⊕ Fin μ₂.arcs.length ≃ Fin μ.arcs.length :=
  letI := Classical.decEq (μ.Ring × μ.Ring)
  finSumFinEquiv.trans <| (finCongr (by
    rw [List.length_append, List.length_map, List.length_map])).trans
    (Equiv.ofBijective G.arcs_perm.idxBij
      ⟨G.arcs_perm.idxBij_injective, G.arcs_perm.idxBij_surjective⟩)

lemma get_arcEquiv (r : Fin μ₁.arcs.length ⊕ Fin μ₂.arcs.length) :
    μ.arcs.get (G.arcEquiv r) = Sum.elim (fun i => Prod.map G.leftPoint G.leftPoint (μ₁.arcs.get i))
      (fun i => Prod.map G.rightPoint G.rightPoint (μ₂.arcs.get i)) r := by
  let _ := Classical.decEq (μ.Ring × μ.Ring)
  simp only [arcEquiv, Equiv.trans_apply, List.get_eq_getElem]
  refine (G.arcs_perm.getElem_idxBij_eq_getElem _).trans ?_
  rcases r with i | i
  · simp [List.getElem_append_left]
  · simp [List.getElem_append_right]

/-- The matching of the rows. -/
def rowEquiv : Fin (μ₁.numRows + μ₂.numRows) ≃ Fin μ.numRows :=
  finSumFinEquiv.symm.trans <| (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans <|
    (Equiv.sumSumSumComm _ _ _ _).trans <|
      (Equiv.sumCongr G.pairRowEquiv G.arcEquiv).trans finSumFinEquiv

lemma rowEquiv_castAdd_row (c : Fin D₁.numCrossings) (t : Fin 2) :
    G.rowEquiv (Fin.castAdd _ (PairMap.row c t)) = PairMap.row (G.leftCrossing c) t := by
  simp [rowEquiv, pairRowEquiv, PairMap.row]

lemma rowEquiv_natAdd_row (c : Fin D₂.numCrossings) (t : Fin 2) :
    G.rowEquiv (Fin.natAdd _ (PairMap.row c t)) = PairMap.row (G.rightCrossing c) t := by
  simp [rowEquiv, pairRowEquiv, PairMap.row]

lemma rowEquiv_castAdd_arc (r : Fin μ₁.arcs.length) :
    G.rowEquiv (Fin.castAdd _ (Fin.natAdd (D₁.numCrossings * 2) r)) =
      Fin.natAdd _ (G.arcEquiv (Sum.inl r)) := by
  simp [rowEquiv]

lemma rowEquiv_natAdd_arc (r : Fin μ₂.arcs.length) :
    G.rowEquiv (Fin.natAdd _ (Fin.natAdd (D₂.numCrossings * 2) r)) =
      Fin.natAdd _ (G.arcEquiv (Sum.inr r)) := by
  simp [rowEquiv]

/-- The resolution glued from two. -/
def state (s₁ : Finset (Fin D₁.numCrossings)) (s₂ : Finset (Fin D₂.numCrossings)) :
    Finset (Fin D.numCrossings) :=
  (joinSets (s₁, s₂)).map (finCongr G.numCrossings_eq).toEmbedding

lemma mem_state_left {s₁ : Finset (Fin D₁.numCrossings)} {s₂ : Finset (Fin D₂.numCrossings)}
    {c : Fin D₁.numCrossings} : G.leftCrossing c ∈ G.state s₁ s₂ ↔ c ∈ s₁ := by
  rw [state, leftCrossing, Finset.mem_map_equiv, Equiv.symm_apply_apply, ← mem_leftPart,
    leftPart_joinSets]

lemma mem_state_right {s₁ : Finset (Fin D₁.numCrossings)} {s₂ : Finset (Fin D₂.numCrossings)}
    {c : Fin D₂.numCrossings} : G.rightCrossing c ∈ G.state s₁ s₂ ↔ c ∈ s₂ := by
  rw [state, rightCrossing, Finset.mem_map_equiv, Equiv.symm_apply_apply, ← mem_rightPart,
    rightPart_joinSets]

lemma isPositive_left (c : Fin D₁.numCrossings) :
    D.isPositive (G.leftCrossing c) = D₁.isPositive c :=
  (G.isPositive_eq _).trans (Fin.append_left _ _ c)

lemma isPositive_right (c : Fin D₂.numCrossings) :
    D.isPositive (G.rightCrossing c) = D₂.isPositive c :=
  (G.isPositive_eq _).trans (Fin.append_right _ _ c)

variable (n : ℕ) (s₁ : Finset (Fin D₁.numCrossings)) (s₂ : Finset (Fin D₂.numCrossings))

lemma first_rowEquiv (r : Fin (μ₁.numRows + μ₂.numRows)) :
    μ.first n (G.state s₁ s₂) (G.rowEquiv r) =
      Fin.append (fun i => G.leftPoint (μ₁.first n s₁ i))
        (fun i => G.rightPoint (μ₂.first n s₂ i)) r := by
  induction r using Fin.addCases with
  | left r =>
    rw [Fin.append_left]
    induction r using Fin.addCases with
    | left q =>
      obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [show Fin.castAdd μ₁.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
        G.rowEquiv_castAdd_row, first_row, first_row]
      simp only [G.mem_state_left, G.corner_left]
      exact (map_crossingFirst G.leftPoint n (x := μ₁.cornerVariable c) (fun _ => rfl) t).symm
    | right q =>
      rw [G.rowEquiv_castAdd_arc]
      simp only [first, Fin.append_right, get_arcEquiv, Sum.elim_inl, Prod.map_fst, Prod.map_snd]
      exact (map_arcPolynomial G.leftPoint n _ _).symm
  | right r =>
    rw [Fin.append_right]
    induction r using Fin.addCases with
    | left q =>
      obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [show Fin.castAdd μ₂.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
        G.rowEquiv_natAdd_row, first_row, first_row]
      simp only [G.mem_state_right, G.corner_right]
      exact (map_crossingFirst G.rightPoint n (x := μ₂.cornerVariable c) (fun _ => rfl) t).symm
    | right q =>
      rw [G.rowEquiv_natAdd_arc]
      simp only [first, Fin.append_right, get_arcEquiv, Sum.elim_inr, Prod.map_fst, Prod.map_snd]
      exact (map_arcPolynomial G.rightPoint n _ _).symm

lemma second_rowEquiv (r : Fin (μ₁.numRows + μ₂.numRows)) :
    μ.second (G.state s₁ s₂) (G.rowEquiv r) =
      Fin.append (fun i => G.leftPoint (μ₁.second s₁ i))
        (fun i => G.rightPoint (μ₂.second s₂ i)) r := by
  induction r using Fin.addCases with
  | left r =>
    rw [Fin.append_left]
    induction r using Fin.addCases with
    | left q =>
      obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [show Fin.castAdd μ₁.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
        G.rowEquiv_castAdd_row, second_row, second_row]
      simp only [G.mem_state_left, G.corner_left]
      exact (map_crossingSecond G.leftPoint (x := μ₁.cornerVariable c) (fun _ => rfl) t).symm
    | right q =>
      rw [G.rowEquiv_castAdd_arc]
      simp only [second, Fin.append_right, get_arcEquiv, Sum.elim_inl, Prod.map_fst, Prod.map_snd,
        map_sub]
  | right r =>
    rw [Fin.append_right]
    induction r using Fin.addCases with
    | left q =>
      obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [show Fin.castAdd μ₂.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
        G.rowEquiv_natAdd_row, second_row, second_row]
      simp only [G.mem_state_right, G.corner_right]
      exact (map_crossingSecond G.rightPoint (x := μ₂.cornerVariable c) (fun _ => rfl) t).symm
    | right q =>
      rw [G.rowEquiv_natAdd_arc]
      simp only [second, Fin.append_right, get_arcEquiv, Sum.elim_inr, Prod.map_fst, Prod.map_snd,
        map_sub]

lemma rowDegree_rowEquiv (r : Fin (μ₁.numRows + μ₂.numRows)) :
    μ.rowDegree n (G.state s₁ s₂) (G.rowEquiv r) =
      Fin.append (μ₁.rowDegree n s₁) (μ₂.rowDegree n s₂) r := by
  induction r using Fin.addCases with
  | left r =>
    rw [Fin.append_left]
    induction r using Fin.addCases with
    | left q =>
      obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [show Fin.castAdd μ₁.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
        G.rowEquiv_castAdd_row, rowDegree_row, rowDegree_row]
      exact if_congr (and_congr_left fun _ => G.mem_state_left) rfl rfl
    | right q =>
      rw [G.rowEquiv_castAdd_arc]
      simp [Marking.rowDegree]
  | right r =>
    rw [Fin.append_right]
    induction r using Fin.addCases with
    | left q =>
      obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [show Fin.castAdd μ₂.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
        G.rowEquiv_natAdd_row, rowDegree_row, rowDegree_row]
      exact if_congr (and_congr_left fun _ => G.mem_state_right) rfl rfl
    | right q =>
      rw [G.rowEquiv_natAdd_arc]
      simp [Marking.rowDegree]

lemma card_state : (G.state s₁ s₂).card = s₁.card + s₂.card := by
  rw [state, Finset.card_map, card_joinSets]

lemma height_state : height D (G.state s₁ s₂) = height D₁ s₁ + height D₂ s₂ := by
  simp only [height, state, joinSets, Equiv.coe_fn_mk, Finset.sum_map, Finset.sum_disjSum,
    Equiv.coe_toEmbedding, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ =>
      congrArg (fun x => if x = true then (-1 : ℤ) else 1) (G.isPositive_left c))
    (Finset.sum_congr rfl fun c _ =>
      congrArg (fun x => if x = true then (-1 : ℤ) else 1) (G.isPositive_right c))

lemma quantumShift_state :
    quantumShift D n (G.state s₁ s₂) = quantumShift D₁ n s₁ + quantumShift D₂ n s₂ := by
  unfold quantumShift
  rw [← (finCongr G.numCrossings_eq).sum_comp, Fin.sum_univ_add]
  simp only [G.isPositive_left, G.isPositive_right, G.mem_state_left, G.mem_state_right]

/-! ### The gluing data and the isomorphism of a glued resolution -/

variable {ε₁ : Fin b₁ → Bool} {ε₂ : Fin b₂ → Bool} {ε : Fin b → Bool}
  (hε₁ : D₁.isInward = ε₁) (hε₂ : D₂.isInward = ε₂) (hε : D.isInward = ε)

lemma gluedPoint_C {τ ν κ σ : Type} (f : τ → MvPolynomial ι (MvPolynomial σ ℚ)) (j : ι → κ)
    (g : ν → κ) (p : MvPolynomial τ ℚ) : gluedPoint f j g (C p) = rename j (subst f p) := by
  have h : (rename j).toRingHom.comp (subst f) = subst fun i => rename j (f i) :=
    MvPolynomial.ringHom_ext (fun q => by simp [subst]) (fun i => by simp [subst])
  exact (eval₂_C _ _ _).trans (RingHom.congr_fun h p).symm

include G hε₁ hε₂ hε in
lemma subst_add_subst :
    subst G.left (boundaryPotential n ε₁) + subst G.right (boundaryPotential n ε₂) =
      C (boundaryPotential n ε) := by
  subst hε₁ hε₂ hε
  refine rename_injective (G.mark ∘ Sum.inl) (G.mark.injective.comp Sum.inl_injective) ?_
  rw [map_add, ← gluedPoint_C G.left _ (G.mark ∘ Sum.inr ∘ Sum.inl),
    ← gluedPoint_C G.right _ (G.mark ∘ Sum.inr ∘ Sum.inr), ← μ₁.sum_first_mul_second n ∅,
    ← μ₂.sum_first_mul_second n ∅, map_sum, map_sum, rename_C]
  rw [← μ.sum_first_mul_second n (G.state ∅ ∅), ← G.rowEquiv.sum_comp]
  simp only [G.first_rowEquiv, G.second_rowEquiv, map_mul]
  rw [Fin.sum_univ_add (a := μ₁.numRows) (b := μ₂.numRows)]
  simp only [Fin.append_left, Fin.append_right]

/-- The gluing of the factorizations. -/
def data : Data n ι (boundaryPotential n ε₁) (boundaryPotential n ε₂) (boundaryPotential n ε) :=
  ⟨G.left, G.right, G.left_degree, G.right_degree, G.subst_add_subst n hε₁ hε₂ hε⟩

lemma rename_extendLeft (p : μ₁.Ring) :
    rename G.mark (extendLeft (ι₂ := μ₂.InternalMark) (G.data n hε₁ hε₂ hε) p) = G.leftPoint p := by
  have h : (rename G.mark).toRingHom.comp
      (extendLeft (ι₂ := μ₂.InternalMark) (G.data n hε₁ hε₂ hε)) = G.leftPoint := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) fun i => by simp [extendLeft, gluedPoint]
    rw [RingHom.comp_apply, extendLeft_C]
    refine Eq.trans ?_ (gluedPoint_C _ _ _ q).symm
    simp only [inclusion, data, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_rename]
  exact RingHom.congr_fun h p

lemma rename_extendRight (p : μ₂.Ring) :
    rename G.mark (extendRight (ι₁ := μ₁.InternalMark) (G.data n hε₁ hε₂ hε) p) =
      G.rightPoint p := by
  have h : (rename G.mark).toRingHom.comp
      (extendRight (ι₁ := μ₁.InternalMark) (G.data n hε₁ hε₂ hε)) = G.rightPoint := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) fun i => by simp [extendRight, gluedPoint]
    rw [RingHom.comp_apply, extendRight_C]
    refine Eq.trans ?_ (gluedPoint_C _ _ _ q).symm
    simp only [inclusion, data, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_rename]
  exact RingHom.congr_fun h p

lemma card_marklessCircle {b' : ℕ} {E : VirtualTangleDiagram b'} {ν : Marking E}
    (h : IsEmpty ν.MarklessCircle) : (Fintype.card ν.MarklessCircle : ZMod 2) = 0 := by
  rw [Fintype.card_eq_zero, Nat.cast_zero]

lemma circleDegree_of_isEmpty {b' : ℕ} {E : VirtualTangleDiagram b'} {ν : Marking E}
    (h : IsEmpty ν.MarklessCircle) (e : ν.CircleBasis n) : ν.circleDegree n e = 0 :=
  Finset.sum_eq_zero fun f _ => h.elim f

/-- The glued map of chains of two resolutions into those of the glued one, on functions. -/
def gluedMap
    (v : (Σ _ : Finset (Fin μ₁.numRows), μ₁.InternalMark →₀ ℕ) ×
        (Σ _ : Finset (Fin μ₂.numRows), μ₂.InternalMark →₀ ℕ) →₀
      MvPolynomial ι (MvPolynomial (Fin b) ℚ)) : Finset (Fin μ.numRows) → μ.Ring :=
  relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv
    (assemble (G.data n hε₁ hε₂ hε) v)

lemma gluedMap_smul (r : MvPolynomial ι (MvPolynomial (Fin b) ℚ))
    (v : (Σ _ : Finset (Fin μ₁.numRows), μ₁.InternalMark →₀ ℕ) ×
        (Σ _ : Finset (Fin μ₂.numRows), μ₂.InternalMark →₀ ℕ) →₀
      MvPolynomial ι (MvPolynomial (Fin b) ℚ)) :
    G.gluedMap n hε₁ hε₂ hε (r • v) =
      rename G.mark (inclusion (ι₁ := μ₁.InternalMark) (ι₂ := μ₂.InternalMark) r) •
        G.gluedMap n hε₁ hε₂ hε v :=
  (congrArg (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv)
    (assemble_smul (G.data n hε₁ hε₂ hε) r v)).trans (relabel_smul_eq _ _ _ _)

variable {i j k : ℤ} (y₁ : μ₁.Summand n i) (y₂ : μ₂.Summand n j) (y : μ.Summand n k)
  (hy : y.1.1 = G.state y₁.1.1 y₂.1.1)

/-- Gluing the chains of two resolutions, as a linear equivalence. -/
def gluedEquiv :
    ((Σ _ : Finset (Fin μ₁.numRows), μ₁.InternalMark →₀ ℕ) ×
        (Σ _ : Finset (Fin μ₂.numRows), μ₂.InternalMark →₀ ℕ) →₀
      MvPolynomial ι (MvPolynomial (Fin b) ℚ)) ≃ₗ[MvPolynomial (Fin b) ℚ]
      (Finset (Fin μ.numRows) → μ.Ring) :=
  ((Finsupp.basis fun _ => basisMonomials ι (MvPolynomial (Fin b) ℚ)).equiv
      (Pi.basis fun _ => basisMonomials _ (MvPolynomial (Fin b) ℚ)) basisEquiv).trans
    (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv)

lemma gluedEquiv_apply
    (v : (Σ _ : Finset (Fin μ₁.numRows), μ₁.InternalMark →₀ ℕ) ×
        (Σ _ : Finset (Fin μ₂.numRows), μ₂.InternalMark →₀ ℕ) →₀
      MvPolynomial ι (MvPolynomial (Fin b) ℚ)) :
    G.gluedEquiv v = G.gluedMap n hε₁ hε₂ hε v := by
  let Φ := G.data n hε₁ hε₂ hε
  let A : ((Σ _ : Finset (Fin μ₁.numRows), μ₁.InternalMark →₀ ℕ) ×
        (Σ _ : Finset (Fin μ₂.numRows), μ₂.InternalMark →₀ ℕ) →₀
      MvPolynomial ι (MvPolynomial (Fin b) ℚ)) →ₗ[MvPolynomial (Fin b) ℚ]
      (Finset (Fin (μ₁.numRows + μ₂.numRows)) →
        GluedRing ι μ₁.InternalMark μ₂.InternalMark (Fin b)) :=
    { toFun := assemble Φ
      map_add' := map_add (assemble Φ)
      map_smul' := fun r u => assemble_smul_external Φ r u }
  refine congrArg (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv) ?_
  suffices h : ((Finsupp.basis fun _ => basisMonomials ι (MvPolynomial (Fin b) ℚ)).equiv
      (Pi.basis fun _ => basisMonomials _ (MvPolynomial (Fin b) ℚ)) basisEquiv).toLinearMap = A from
    LinearMap.congr_fun h v
  exact Module.Basis.ext _ fun x =>
    (Module.Basis.equiv_apply _ _ _ _).trans (assemble_basis Φ x).symm

omit hy in
lemma koszulDifferential_gluedMap
    (v : (Σ _ : Finset (Fin μ₁.numRows), μ₁.InternalMark →₀ ℕ) ×
        (Σ _ : Finset (Fin μ₂.numRows), μ₂.InternalMark →₀ ℕ) →₀
      MvPolynomial ι (MvPolynomial (Fin b) ℚ)) :
    koszulDifferential (μ.first n (G.state s₁ s₂)) (μ.second (G.state s₁ s₂))
        (G.gluedMap n hε₁ hε₂ hε v) =
      G.gluedMap n hε₁ hε₂ hε (glueDifferential (G.data n hε₁ hε₂ hε) (μ₁.koszulPart n hε₁ s₁)
        (μ₂.koszulPart n hε₂ s₂) v) := by
  refine (koszulDifferential_relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv
    (a' := μ.first n (G.state s₁ s₂)) (b' := μ.second (G.state s₁ s₂))
    (a := Fin.append (fun i => extendLeft (ι₂ := μ₂.InternalMark) (G.data n hε₁ hε₂ hε)
        (μ₁.first n s₁ i))
      fun i => extendRight (ι₁ := μ₁.InternalMark) (G.data n hε₁ hε₂ hε) (μ₂.first n s₂ i))
    (b := Fin.append (fun i => extendLeft (ι₂ := μ₂.InternalMark) (G.data n hε₁ hε₂ hε)
        (μ₁.second s₁ i))
      fun i => extendRight (ι₁ := μ₁.InternalMark) (G.data n hε₁ hε₂ hε) (μ₂.second s₂ i))
    (fun r => ?_) (fun r => ?_) (assemble (G.data n hε₁ hε₂ hε) v)).trans (congrArg _ ?_)
  · rw [G.first_rowEquiv]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r
    · rw [Fin.append_left, Fin.append_left]
      exact (G.rename_extendLeft n hε₁ hε₂ hε _).symm
    · rw [Fin.append_right, Fin.append_right]
      exact (G.rename_extendRight n hε₁ hε₂ hε _).symm
  · rw [G.second_rowEquiv]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r
    · rw [Fin.append_left, Fin.append_left]
      exact (G.rename_extendLeft n hε₁ hε₂ hε _).symm
    · rw [Fin.append_right, Fin.append_right]
      exact (G.rename_extendRight n hε₁ hε₂ hε _).symm
  unfold Marking.koszulPart
  exact (assemble_glueDifferential (G.data n hε₁ hε₂ hε) _ _ _ _ _ _ v).symm

omit hy in
lemma glueDifferential_summand :
    glueDifferential (G.data n hε₁ hε₂ hε) (μ₁.summand n hε₁ i y₁) (μ₂.summand n hε₂ j y₂) =
      glueDifferential (G.data n hε₁ hε₂ hε) (μ₁.koszulPart n hε₁ y₁.1.1)
        (μ₂.koszulPart n hε₂ y₂.1.1) :=
  glueDifferential_shift (G.data n hε₁ hε₂ hε) (μ₁.koszulPart n hε₁ y₁.1.1)
    (μ₂.koszulPart n hε₂ y₂.1.1) (card_marklessCircle G.markless_left) _
    (card_marklessCircle G.markless_right) _

omit hy in
lemma parity_summand (x : (glue (G.data n hε₁ hε₂ hε) (μ₁.summand n hε₁ i y₁)
    (μ₂.summand n hε₂ j y₂)).Index) :
    (μ.summand n hε k y).parity (basisEquiv.trans (relabelIndex G.mark G.rowEquiv) x) =
      (glue (G.data n hε₁ hε₂ hε) (μ₁.summand n hε₁ i y₁) (μ₂.summand n hε₂ j y₂)).parity x := by
  obtain ⟨⟨⟨S₁, e₁⟩, ⟨S₂, e₂⟩⟩, a⟩ := x
  show (((joinSets (S₁, S₂)).map G.rowEquiv.toEmbedding).card : ZMod 2) +
      (Fintype.card μ.MarklessCircle : ZMod 2) =
    ((S₁.card : ZMod 2) + (Fintype.card μ₁.MarklessCircle : ZMod 2)) +
      ((S₂.card : ZMod 2) + (Fintype.card μ₂.MarklessCircle : ZMod 2))
  rw [Finset.card_map, card_joinSets, card_marklessCircle G.markless,
    card_marklessCircle G.markless_left, card_marklessCircle G.markless_right]
  simp

include hy in
lemma degree_summand (x : (glue (G.data n hε₁ hε₂ hε) (μ₁.summand n hε₁ i y₁)
    (μ₂.summand n hε₂ j y₂)).Index) :
    (μ.summand n hε k y).degree (basisEquiv.trans (relabelIndex G.mark G.rowEquiv) x) =
      (glue (G.data n hε₁ hε₂ hε) (μ₁.summand n hε₁ i y₁) (μ₂.summand n hε₂ j y₂)).degree x := by
  obtain ⟨⟨⟨S₁, e₁⟩, ⟨S₂, e₂⟩⟩, a⟩ := x
  show -(y.1.1.card : ℤ) +
      ∑ r ∈ (joinSets (S₁, S₂)).map G.rowEquiv.toEmbedding, μ.rowDegree n y.1.1 r +
      2 * (((Finsupp.domCongr G.mark (Finsupp.sumFinsuppEquivProdFinsupp.symm
        (a, Finsupp.sumFinsuppEquivProdFinsupp.symm (e₁, e₂)))).degree : ℕ) : ℤ) +
      (quantumShift D n y.1.1 + μ.circleDegree n y.2) =
    (-(y₁.1.1.card : ℤ) + ∑ r ∈ S₁, μ₁.rowDegree n y₁.1.1 r + 2 * (e₁.degree : ℤ) +
        (quantumShift D₁ n y₁.1.1 + μ₁.circleDegree n y₁.2)) +
      (-(y₂.1.1.card : ℤ) + ∑ r ∈ S₂, μ₂.rowDegree n y₂.1.1 r + 2 * (e₂.degree : ℤ) +
        (quantumShift D₂ n y₂.1.1 + μ₂.circleDegree n y₂.2)) +
      2 * (a.degree : ℤ)
  rw [hy, circleDegree_of_isEmpty n G.markless, circleDegree_of_isEmpty n G.markless_left,
    circleDegree_of_isEmpty n G.markless_right, G.card_state, G.quantumShift_state,
    Finset.sum_map]
  simp only [Equiv.coe_toEmbedding, G.rowDegree_rowEquiv, sum_joinSets,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]
  rw [show (Finsupp.sumFinsuppEquivProdFinsupp.symm
      (a, Finsupp.sumFinsuppEquivProdFinsupp.symm (e₁, e₂))).degree =
        a.degree + (e₁.degree + e₂.degree) by
    simp [Finsupp.degree_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply,
      Finset.sum_disjSum]]
  push_cast
  ring

include hy in
lemma differential_summand :
    (μ.summand n hε k y).differential ∘ₗ G.gluedEquiv.toLinearMap =
      G.gluedEquiv.toLinearMap ∘ₗ
        (glue (G.data n hε₁ hε₂ hε) (μ₁.summand n hε₁ i y₁)
            (μ₂.summand n hε₂ j y₂)).differential := by
  refine LinearMap.ext fun v => ?_
  have hd : (μ.summand n hε k y).differential = (μ.koszulPart n hε y.1.1).differential :=
    (shift_differential _ _ _).trans (if_pos (card_marklessCircle G.markless))
  refine (congrArg (fun f => f (G.gluedEquiv v)) hd).trans ?_
  refine (congrArg (koszulDifferential (μ.first n y.1.1) (μ.second y.1.1))
    (G.gluedEquiv_apply n hε₁ hε₂ hε v)).trans ?_
  rw [hy]
  refine (G.koszulDifferential_gluedMap n y₁.1.1 y₂.1.1 hε₁ hε₂ hε v).trans ?_
  refine ((G.gluedEquiv_apply n hε₁ hε₂ hε (glueDifferential (G.data n hε₁ hε₂ hε)
    (μ₁.koszulPart n hε₁ y₁.1.1) (μ₂.koszulPart n hε₂ y₂.1.1) v)).symm.trans ?_)
  have e₁ := (LinearMap.congr_fun (G.glueDifferential_summand n hε₁ hε₂ hε y₁ y₂) v).symm
  have e₂ := (glue_differential_apply (G.data n hε₁ hε₂ hε) (μ₁.summand n hε₁ i y₁)
        (μ₂.summand n hε₂ j y₂) v).symm
  have e₃ := congrArg G.gluedEquiv (e₁.trans e₂)
  exact e₃.trans (LinearMap.comp_apply G.gluedEquiv.toLinearMap _ v).symm

/-- A resolution of the glued diagram is glued from those of the two. -/
def summandIso :
    glue (G.data n hε₁ hε₂ hε) (μ₁.summand n hε₁ i y₁) (μ₂.summand n hε₂ j y₂) ≅
      μ.summand n hε k y :=
  MatrixFactorization.isoOfBasis (G.gluedEquiv)
    (basisEquiv.trans (relabelIndex G.mark G.rowEquiv))
    (fun x => orderUnit G.rowEquiv (basisEquiv x).1)
    (fun x => by
      refine (G.gluedEquiv_apply n hε₁ hε₂ hε _).trans ?_
      refine (congrArg (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv)
        (assemble_basis (G.data n hε₁ hε₂ hε) x)).trans ?_
      exact relabel_basis G.mark G.rowEquiv _)
    (G.parity_summand n hε₁ hε₂ hε y₁ y₂ y) (G.degree_summand n hε₁ hε₂ hε y₁ y₂ y hy)
    (G.differential_summand n hε₁ hε₂ hε y₁ y₂ y hy)

lemma summandIso_hom_apply
    (v : (glue (G.data n hε₁ hε₂ hε) (μ₁.summand n hε₁ i y₁) (μ₂.summand n hε₂ j y₂)).Carrier) :
    (G.summandIso n hε₁ hε₂ hε y₁ y₂ y hy).hom.1 v = G.gluedMap n hε₁ hε₂ hε v :=
  G.gluedEquiv_apply n hε₁ hε₂ hε v

/-! ### The maps at the crossings -/

/-- Gluing with a fixed vector of the second diagram, as a semilinear map. -/
def gluedWith (v₂ : Finset (Fin μ₂.numRows) → μ₂.Ring) :
    (Finset (Fin μ₁.numRows) → μ₁.Ring) →ₛₗ[G.leftPoint] (Finset (Fin μ.numRows) → μ.Ring) where
  toFun v₁ := relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv
    (productVec (G.data n hε₁ hε₂ hε) v₁ v₂)
  map_add' u v := by rw [productVec_add_left, map_add]
  map_smul' r v := by
    rw [productVec_smul_left, relabel_smul_eq, renameEquiv_apply, rename_extendLeft]

/-- Gluing with a fixed vector of the first diagram, as a semilinear map. -/
def gluedWith' (v₁ : Finset (Fin μ₁.numRows) → μ₁.Ring) :
    (Finset (Fin μ₂.numRows) → μ₂.Ring) →ₛₗ[G.rightPoint] (Finset (Fin μ.numRows) → μ.Ring) where
  toFun v₂ := relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv
    (productVec (G.data n hε₁ hε₂ hε) v₁ v₂)
  map_add' u v := by rw [productVec_add_right, map_add]
  map_smul' r v := by
    rw [productVec_smul_right, relabel_smul_eq, renameEquiv_apply, rename_extendRight]

lemma koszulTerm_gluedWith (x y : μ₁.Ring) {r : Fin μ₁.numRows} (r' : Fin μ.numRows)
    (hr : G.rowEquiv (Fin.castAdd _ r) = r') (v₁ : Finset (Fin μ₁.numRows) → μ₁.Ring)
    (v₂ : Finset (Fin μ₂.numRows) → μ₂.Ring) :
    koszulTerm (fun _ => G.leftPoint x) (fun _ => G.leftPoint y) r'
        (G.gluedWith n hε₁ hε₂ hε v₂ v₁) =
      G.gluedWith n hε₁ hε₂ hε (fun S => (-1) ^ S.card * v₂ S)
        (koszulTerm (fun _ => x) (fun _ => y) r v₁) := by
  subst hr
  exact (koszulTerm_relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv
    (a := fun _ => extendLeft (ι₂ := μ₂.InternalMark) (G.data n hε₁ hε₂ hε) x)
    (b := fun _ => extendLeft (ι₂ := μ₂.InternalMark) (G.data n hε₁ hε₂ hε) y)
    (fun _ => (G.rename_extendLeft n hε₁ hε₂ hε x).symm)
    (fun _ => (G.rename_extendLeft n hε₁ hε₂ hε y).symm) _ _).trans
      (congrArg (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv)
        (koszulTerm_castAdd_productVec (G.data n hε₁ hε₂ hε) x y r v₁ v₂))

lemma koszulTerm_gluedWith' (x y : μ₂.Ring) {r : Fin μ₂.numRows} (r' : Fin μ.numRows)
    (hr : G.rowEquiv (Fin.natAdd _ r) = r') (v₁ : Finset (Fin μ₁.numRows) → μ₁.Ring)
    (v₂ : Finset (Fin μ₂.numRows) → μ₂.Ring) :
    koszulTerm (fun _ => G.rightPoint x) (fun _ => G.rightPoint y) r'
        (G.gluedWith' n hε₁ hε₂ hε v₁ v₂) =
      G.gluedWith' n hε₁ hε₂ hε v₁ (koszulTerm (fun _ => x) (fun _ => y) r v₂) := by
  subst hr
  exact (koszulTerm_relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv
    (a := fun _ => extendRight (ι₁ := μ₁.InternalMark) (G.data n hε₁ hε₂ hε) x)
    (b := fun _ => extendRight (ι₁ := μ₁.InternalMark) (G.data n hε₁ hε₂ hε) y)
    (fun _ => (G.rename_extendRight n hε₁ hε₂ hε x).symm)
    (fun _ => (G.rename_extendRight n hε₁ hε₂ hε y).symm) _ _).trans
      (congrArg (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv)
        (koszulTerm_natAdd_productVec (G.data n hε₁ hε₂ hε) x y r v₁ v₂))

lemma neighbourMap_gluedWith (c : Fin D₁.numCrossings)
    (v₁ : Finset (Fin μ₁.numRows) → μ₁.Ring) (v₂ : Finset (Fin μ₂.numRows) → μ₂.Ring) :
    μ.neighbourMap n (G.state s₁ s₂) (G.leftCrossing c) (G.gluedWith n hε₁ hε₂ hε v₂ v₁) =
      G.gluedWith n hε₁ hε₂ hε v₂ (μ₁.neighbourMap n s₁ c v₁) := by
  refine (PairMap.map_intertwine G.leftPoint (G.gluedWith n hε₁ hε₂ hε v₂)
    (fun x y x' y' u u' f => ?_) _ (fun p => ?_) v₁).symm
  · simp only [twoRowOperator, LinearMap.comp_apply]
    refine Eq.trans ?_ (congrArg (koszulTerm (fun _ => G.leftPoint x) (fun _ => G.leftPoint y) _)
      (G.koszulTerm_gluedWith n hε₁ hε₂ hε x' y' _ (G.rowEquiv_castAdd_row c u') f v₂)).symm
    refine Eq.trans ?_ (G.koszulTerm_gluedWith n hε₁ hε₂ hε x y _ (G.rowEquiv_castAdd_row c u)
      _ _).symm
    refine congrArg (fun w => G.gluedWith n hε₁ hε₂ hε w _) (funext fun S => ?_)
    obtain h | h := neg_one_pow_eq_or μ₂.Ring S.card
    · exact (((congrArg (· * _) h).trans (one_mul _)).trans
        ((congrArg (· * v₂ S) h).trans (one_mul _))).symm
    · exact (((congrArg (· * _) h).trans (neg_one_mul _)).trans
        ((congrArg Neg.neg ((congrArg (· * v₂ S) h).trans (neg_one_mul _))).trans (neg_neg _))).symm
  · refine Matrix.ext fun i j => ?_
    rw [show μ.cornerVariable (G.leftCrossing c) = fun k => G.leftPoint (μ₁.cornerVariable c k) from
      funext (G.corner_left c)]
    by_cases hc : c ∈ s₁
    · rw [if_pos (G.mem_state_left.2 hc), if_pos hc]
      fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [chiZero, map_crossCoeff]
    · rw [if_neg (mt G.mem_state_left.1 hc), if_neg hc]
      fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [chiOne, map_crossCoeff]

lemma neighbourMap_gluedWith' (c : Fin D₂.numCrossings)
    (v₁ : Finset (Fin μ₁.numRows) → μ₁.Ring) (v₂ : Finset (Fin μ₂.numRows) → μ₂.Ring) :
    μ.neighbourMap n (G.state s₁ s₂) (G.rightCrossing c) (G.gluedWith' n hε₁ hε₂ hε v₁ v₂) =
      G.gluedWith' n hε₁ hε₂ hε v₁ (μ₂.neighbourMap n s₂ c v₂) := by
  refine (PairMap.map_intertwine G.rightPoint (G.gluedWith' n hε₁ hε₂ hε v₁)
    (fun x y x' y' u u' f => ?_) _ (fun p => ?_) v₂).symm
  · simp only [twoRowOperator, LinearMap.comp_apply]
    refine Eq.trans ?_ (congrArg (koszulTerm (fun _ => G.rightPoint x) (fun _ => G.rightPoint y) _)
      (G.koszulTerm_gluedWith' n hε₁ hε₂ hε x' y' _ (G.rowEquiv_natAdd_row c u') v₁ f)).symm
    exact (G.koszulTerm_gluedWith' n hε₁ hε₂ hε x y _ (G.rowEquiv_natAdd_row c u) v₁ _).symm
  · refine Matrix.ext fun i j => ?_
    rw [show μ.cornerVariable (G.rightCrossing c) = fun k => G.rightPoint
        (μ₂.cornerVariable c k) from
      funext (G.corner_right c)]
    by_cases hc : c ∈ s₂
    · rw [if_pos (G.mem_state_right.2 hc), if_pos hc]
      fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [chiZero, map_crossCoeff]
    · rw [if_neg (mt G.mem_state_right.1 hc), if_neg hc]
      fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [chiOne, map_crossCoeff]

/-- The map at a crossing of the first diagram as a map over the boundary points. -/
abbrev leftEdge (c : Fin D₁.numCrossings) :
    (koszulModule μ₁.InternalMark (Fin b₁) fun _ : Finset (Fin μ₁.numRows) => (0 : ℤ)).Carrier
      →ₗ[MvPolynomial (Fin b₁) ℚ]
    (koszulModule μ₁.InternalMark (Fin b₁) fun _ : Finset (Fin μ₁.numRows) => (0 : ℤ)).Carrier :=
  (μ₁.neighbourMap n s₁ c).restrictScalars (MvPolynomial (Fin b₁) ℚ)

/-- The map at a crossing of the second diagram as a map over the boundary points. -/
abbrev rightEdge (c : Fin D₂.numCrossings) :
    (koszulModule μ₂.InternalMark (Fin b₂) fun _ : Finset (Fin μ₂.numRows) => (0 : ℤ)).Carrier
      →ₗ[MvPolynomial (Fin b₂) ℚ]
    (koszulModule μ₂.InternalMark (Fin b₂) fun _ : Finset (Fin μ₂.numRows) => (0 : ℤ)).Carrier :=
  (μ₂.neighbourMap n s₂ c).restrictScalars (MvPolynomial (Fin b₂) ℚ)

lemma neighbourMap_gluedMap (c : Fin D₁.numCrossings)
    (v : (Σ _ : Finset (Fin μ₁.numRows), μ₁.InternalMark →₀ ℕ) ×
        (Σ _ : Finset (Fin μ₂.numRows), μ₂.InternalMark →₀ ℕ) →₀
      MvPolynomial ι (MvPolynomial (Fin b) ℚ)) :
    μ.neighbourMap n (G.state s₁ s₂) (G.leftCrossing c) (G.gluedMap n hε₁ hε₂ hε v) =
      G.gluedMap n hε₁ hε₂ hε (tensorMap (G.data n hε₁ hε₂ hε).left (G.data n hε₁ hε₂ hε).right
        (leftEdge n s₁ c (μ₁ := μ₁))
        (LinearMap.id : (koszulModule μ₂.InternalMark (Fin b₂)
          fun _ : Finset (Fin μ₂.numRows) => (0 : ℤ)).Carrier →ₗ[_] _) v) := by
  induction v using Finsupp.induction_linear with
  | zero =>
    refine (congrArg (μ.neighbourMap n _ _) ((congrArg _ (map_zero _)).trans (map_zero _))).trans ?_
    refine (map_zero _).trans (Eq.symm ?_)
    exact ((congrArg _ ((congrArg _ (map_zero _)).trans (map_zero _))).trans (map_zero _))
  | add u u' hu hu' =>
    refine (congrArg (μ.neighbourMap n _ _)
      ((congrArg _ (map_add _ u u')).trans (map_add _ _ _))).trans ?_
    refine (map_add _ _ _).trans ((congrArg₂ (· + ·) hu hu').trans (Eq.symm ?_))
    exact (congrArg _ ((congrArg _ (map_add _ u u')).trans (map_add _ _ _))).trans (map_add _ _ _)
  | single z r =>
    obtain ⟨x₁, x₂⟩ := z
    rw [← mul_one r, ← Finsupp.smul_single']
    refine (congrArg (μ.neighbourMap n _ _) (G.gluedMap_smul n hε₁ hε₂ hε r _)).trans ?_
    refine (map_smul _ _ _).trans (Eq.symm ?_)
    refine (congrArg (G.gluedMap n hε₁ hε₂ hε) (map_smul _ r _)).trans ?_
    refine (G.gluedMap_smul n hε₁ hε₂ hε r _).trans (congrArg _ ?_)
    refine (congrArg (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv)
      (assemble_tensorMap (G.data n hε₁ hε₂ hε) _ _ x₁ x₂)).trans ?_
    refine Eq.trans ?_ (congrArg (μ.neighbourMap n _ _) (congrArg
      (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv)
      (assemble_single (G.data n hε₁ hε₂ hε) (x₁, x₂) 1))).symm
    rw [map_one, one_smul]
    exact (G.neighbourMap_gluedWith n s₁ s₂ hε₁ hε₂ hε c _ _).symm

lemma neighbourMap_gluedMap' (c : Fin D₂.numCrossings)
    (v : (Σ _ : Finset (Fin μ₁.numRows), μ₁.InternalMark →₀ ℕ) ×
        (Σ _ : Finset (Fin μ₂.numRows), μ₂.InternalMark →₀ ℕ) →₀
      MvPolynomial ι (MvPolynomial (Fin b) ℚ)) :
    μ.neighbourMap n (G.state s₁ s₂) (G.rightCrossing c) (G.gluedMap n hε₁ hε₂ hε v) =
      G.gluedMap n hε₁ hε₂ hε (tensorMap (G.data n hε₁ hε₂ hε).left (G.data n hε₁ hε₂ hε).right
        (LinearMap.id : (koszulModule μ₁.InternalMark (Fin b₁)
          fun _ : Finset (Fin μ₁.numRows) => (0 : ℤ)).Carrier →ₗ[_] _)
        (rightEdge n s₂ c (μ₂ := μ₂)) v) := by
  induction v using Finsupp.induction_linear with
  | zero =>
    refine (congrArg (μ.neighbourMap n _ _) ((congrArg _ (map_zero _)).trans (map_zero _))).trans ?_
    refine (map_zero _).trans (Eq.symm ?_)
    exact ((congrArg _ ((congrArg _ (map_zero _)).trans (map_zero _))).trans (map_zero _))
  | add u u' hu hu' =>
    refine (congrArg (μ.neighbourMap n _ _)
      ((congrArg _ (map_add _ u u')).trans (map_add _ _ _))).trans ?_
    refine (map_add _ _ _).trans ((congrArg₂ (· + ·) hu hu').trans (Eq.symm ?_))
    exact (congrArg _ ((congrArg _ (map_add _ u u')).trans (map_add _ _ _))).trans (map_add _ _ _)
  | single z r =>
    obtain ⟨x₁, x₂⟩ := z
    rw [← mul_one r, ← Finsupp.smul_single']
    refine (congrArg (μ.neighbourMap n _ _) (G.gluedMap_smul n hε₁ hε₂ hε r _)).trans ?_
    refine (map_smul _ _ _).trans (Eq.symm ?_)
    refine (congrArg (G.gluedMap n hε₁ hε₂ hε) (map_smul _ r _)).trans ?_
    refine (G.gluedMap_smul n hε₁ hε₂ hε r _).trans (congrArg _ ?_)
    refine (congrArg (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv)
      (assemble_tensorMap (G.data n hε₁ hε₂ hε) _ _ x₁ x₂)).trans ?_
    refine Eq.trans ?_ (congrArg (μ.neighbourMap n _ _) (congrArg
      (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) G.mark) G.rowEquiv)
      (assemble_single (G.data n hε₁ hε₂ hε) (x₁, x₂) 1))).symm
    rw [map_one, one_smul]
    exact (G.neighbourMap_gluedWith' n s₁ s₂ hε₁ hε₂ hε c _ _).symm

end GluedMarking

end Canon.LinkHomology.KhovanovRozansky

end
