import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LetterSquare

/-!
# The differential of a positive letter

On open webs, the map of a positive letter is the map `M_(i+1) → M_i` of the complex of the
crossing, up to a sign.

## Main definitions

* `WebsterWilliamson.Web.Move.raiseRing`: the map of a positive letter, between rings.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.PivotImage.push_ringEquiv`: the direct image for a
  pivot.
* `WebsterWilliamson.Web.Move.raiseRing_eq_squareDown`: the map of a positive letter.
-/

open CategoryTheory MvPolynomial Soergel Soergel.Singular

noncomputable section

universe w

namespace WebsterWilliamson

open QuotientStack Web

variable {N : ℕ}

/-- The direct image for a pivot, on the rings of open webs. -/
theorem QuotientStack.FlagTheory.PivotImage.push_ringEquiv {k R : Type} [Field k] [CommRing R]
    [IsDomain R] {T : FlagTheory.{w} k R} (I : T.PivotImage) (u : T.UnitClass) {V : Web N}
    [Finite V.Vertex] [Fintype V.Edge] (hV : V.IsOpen) {p : V.Pivot} (hp' : p.web.IsOpen)
    (hp : Function.Injective (V.edge (V.left p.vertex))) {S : Finset (Fin N)}
    (hS : ∀ i, i ∈ S ↔ i ≠ p.index ∧ V.vertex p.vertex i = V.vertex p.vertex p.index)
    (y : V.ring R) :
    I.push p hp (u.ringEquiv hp' (p.toWeb.ringMap R y)) = (-1 : R) ^ S.card • u.ringEquiv hV
      ((∏ i ∈ S, (strandVariable R p.eq_of_right -
        strandVariable R (x := V.left p.vertex) (i := i) fun _ h ↦ hp h)) * y) := by
  obtain ⟨f, rfl⟩ := Web.surjective_toRing y
  refine (I.push_eq p hp (z := u.ringEquiv hV (V.toRing R f)) ?_).trans ?_
  · rw [p.toWeb.ringMap_toRing]
    exact (u.pull_symmetricClass_eq p.toWeb (p.entry k).openPart.isSmooth_inclusion _
      (fun _ _ _ _ ↦ rfl) f).symm
  · let v : Option (Fin N) → V.ring R
      | some i => strandVariable R (x := V.left p.vertex) (i := i) fun _ h ↦ hp h
      | none => strandVariable R p.eq_of_right
    rw [u.eval_ringEquiv hV (v := v) fun i y ↦ by cases i <;> exact u.mul_ringEquiv hV _ y,
      ← Finset.prod_subtype S hS fun i ↦ (X (some i) - X none : MvPolynomial (Option (Fin N)) R),
      map_prod, ← map_smul, ← smul_mul_assoc, Algebra.smul_def, map_pow, map_neg, map_one,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    simp [v]

namespace Web

section

variable {V W : Web N} {R : Type} [CommRing R]

theorem sendsRoots_prod {x : W.Edge} (hx : Function.Injective (W.edge x)) (S : Finset (Fin N)) :
    SendsRoots (W.edgeClass R x) S (∏ i ∈ S, (Polynomial.X -
      Polynomial.C (strandVariable R (x := x) (i := i) fun _ h ↦ hx h))) := by
  refine ⟨∏ i ∈ S, (Polynomial.X - Polynomial.C ⟨X i, X_mem_blockInvariants fun _ h ↦ hx h⟩), ?_,
    ?_⟩
  · simp [rootPoly, Polynomial.map_prod]
  · simp [strandVariable, Polynomial.map_prod]

variable [IsDomain R] [Fintype W.Edge] (f : V.Hom W)

theorem Hom.ringMap_strandVariable {x : W.Edge} {i : Fin N}
    (hi : ∀ j, W.edge x j = W.edge x i → j = i) :
    f.ringMap R (strandVariable R hi) =
      strandVariable R (x := f.edge x) fun j h ↦ hi j (f.edge_eq x j i h) :=
  f.ringMap_edgeClass x ⟨X i, X_mem_blockInvariants hi⟩ _

/-- The value of a monic polynomial with given roots, if these roots become variables. -/
theorem Hom.ringMap_eval {x y : W.Edge} {x' y' : V.Edge} (hx : x' = f.edge x) (hy : y' = f.edge y)
    (hinj : Function.Injective (V.edge x')) {q : Fin N}
    (hq : ∀ j, W.edge y j = W.edge y q → j = q) (hq' : ∀ j, V.edge y' j = V.edge y' q → j = q)
    {S : Finset (Fin N)} {E : Polynomial (W.ring R)} (hE : SendsRoots (W.edgeClass R x) S E) :
    f.ringMap R (E.eval (strandVariable R hq)) =
      ∏ i ∈ S, (strandVariable R hq' - strandVariable R (x := x') (i := i) fun _ h ↦ hinj h) := by
  subst hx hy
  refine (Polynomial.eval₂_at_apply (f.ringMap R).toRingHom _).symm.trans ?_
  rw [← Polynomial.eval_map, (f.sendsRoots_ringMap hE).unique (sendsRoots_prod hinj S),
    Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact congrArg (· - _) (f.ringMap_strandVariable hq)

end

end Web

namespace QuotientStack.FlagTheory

variable {k R : Type} [Field k] [CommRing R] [IsDomain R] {T : FlagTheory.{w} k R}
  (u : T.UnitClass) {W : Web N} [Finite W.Vertex] [Fintype W.Edge] (hW : W.IsOpen)

omit [IsDomain R] in
theorem constantTerm_pull (x : W.Edge) (y : T.H (W.stack k)) :
    T.constantTerm W x (T.pull (W.isSmooth_fromFlagsAt {x} k) y) = y := by
  classical
  let e₀ : blockExponents (W.edge x) := ⟨0, by simp [mem_blockExponents]⟩
  have h : T.edgeMap W x (blockExponents (W.edge x)) (Pi.single e₀ y) =
      T.pull (W.isSmooth_fromFlagsAt {x} k) y := by
    rw [edgeMap_apply, Finset.sum_eq_single_of_mem e₀ (Finset.mem_univ _) fun e _ he ↦ by
      rw [Pi.single_eq_of_ne he, map_zero, map_zero], Pi.single_eq_same]
    simp [e₀, monomialOf]
  rw [← h]
  refine (congrFun ((LinearEquiv.ofBijective _ (T.bijective_edgeMap (W := W) (x₀ := x)
    rfl)).symm_apply_apply _) e₀).trans (Pi.single_eq_same ..)

/-- The highest coefficient for an index that is split off, on the rings of open webs. -/
theorem UnitClass.exists_splitImage_eq {x : W.Edge} {p : Fin N} (hW' : (W.splitOff x p).IsOpen)
    (hp : ∀ j, (W.splitOff x p).edge x j = (W.splitOff x p).edge x p → j = p) :
    ∃ c : (W.splitOff x p).ring R →+ W.ring R,
      (∀ s y, c ((W.fromSplitOff x p).ringMap R s * y) = s * c y) ∧
      (∀ j < W.strandSize x p,
        c (strandVariable R hp ^ j) = if j = W.strandSize x p - 1 then 1 else 0) ∧
      ∀ y, u.ringEquiv hW (c y) = T.splitImage W x p (u.ringEquiv hW' y) :=
  exists_coefficient_eq (T.bijective_powerSum_fromSplitOff W x p)
    ⟨_, Nat.sub_lt (W.strandSize_pos x p) one_pos⟩ (u.ringEquiv hW).toAddEquiv
    (u.ringEquiv hW').toAddEquiv ((W.fromSplitOff x p).ringMap R).toRingHom
    (z := strandVariable R hp) fun j s ↦ (u.pow_mul_ringEquiv hW' hp j _).symm.trans
      (congrArg _ (u.pull_map_ringEquiv hW hW' (W.isSplit_fromSplitOff x p).isSmooth s).symm)

end QuotientStack.FlagTheory

namespace Web.Move

variable {k R : Type} [Field k] [CommRing R] [IsDomain R] {T : FlagTheory.{w} k R}
  (u : T.UnitClass) (I : T.PivotImage) {W W' : Web N} [Finite W.Vertex] [Fintype W.Edge]
  (m : W.Move W')

omit [Finite W.Vertex] [Fintype W.Edge] in
theorem isSmooth_webMap (k : Type) [Field k] : ((m.pivot.webMap
    (f := m.web.fromFlagsAt {m.leftEdge}) Function.injective_id).map k).IsSmooth :=
  m.pivot.isSmooth_webMap Function.injective_id k fun _ _ _ ↦ id

/-- The direct image for the closed substack that belongs to the web in which the index is split
off the vertex. -/
def closedImage : T.H (m.pivot.web.stack k) →ₗ[R] T.H (m.web.stack k) :=
  T.constantTerm m.web m.leftEdge ∘ₗ I.push m.flagPivot m.injective_edge_flagPivot ∘ₗ
    T.pull (m.isSmooth_webMap k)

omit [IsDomain R] in
theorem raise_apply (y : T.H (W'.stack k)) : m.raise I y =
    T.splitImage W m.leftEdge m.index (T.splitImage m.leftWeb m.rightEdge m.index
      (m.closedImage I (T.pull m.isMerge_target.isSmooth y))) := by
  have h : T.pull m.isSmooth_flagTarget y =
      T.pull (m.isSmooth_webMap k) (T.pull m.isMerge_target.isSmooth y) :=
    (T.pull_pull_of_eq _ _ _ (Hom.map_comp _ _) y).symm
  rw [raise, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    h, closedImage, LinearMap.comp_apply, LinearMap.comp_apply]

/-- The direct image for the closed substack, on the rings of open webs. -/
theorem closedImage_ringEquiv (hV : m.web.IsOpen) (hK : m.pivot.web.IsOpen) {S : Finset (Fin N)}
    (hS : ∀ i, i ∈ S ↔ i ≠ m.index ∧
      W.vertex (m.vertex m.center) i = W.vertex (m.vertex m.center) m.index)
    {E : Polynomial (m.web.ring R)} (hE : SendsRoots (m.web.edgeClass R m.leftEdge) S E)
    (y : m.web.ring R) :
    m.closedImage I (u.ringEquiv hK (m.pivot.toWeb.ringMap R y)) = (-1 : R) ^ S.card •
      u.ringEquiv hV (E.eval (strandVariable R m.pivot.eq_of_right) * y) := by
  have hF : m.flagWeb.IsOpen := ⟨hV.injective_right, hV.exists_lt⟩
  have hP : m.flagPivot.web.IsOpen := ⟨hV.injective_right, hV.exists_lt⟩
  let f : m.flagWeb.Hom m.web := m.web.fromFlagsAt {m.leftEdge}
  let g : m.flagPivot.web.Hom m.pivot.web := m.pivot.webMap (f := f) Function.injective_id
  have h₁ := f.ringMap_eval (x := m.leftEdge) (y := m.rightEdge) rfl rfl m.injective_edge_flagPivot
    m.pivot.eq_of_right m.flagPivot.eq_of_right hE
  have h₃ : g.ringMap R (m.pivot.toWeb.ringMap R y) =
      m.flagPivot.toWeb.ringMap R (f.ringMap R y) :=
    (m.pivot.toWeb.ringMap_comp g y).symm.trans (f.ringMap_comp m.flagPivot.toWeb y)
  have h₄ : T.pull (m.isSmooth_webMap k) (u.ringEquiv hK (m.pivot.toWeb.ringMap R y)) =
      u.ringEquiv hP (m.flagPivot.toWeb.ringMap R (f.ringMap R y)) :=
    (u.pull_map_ringEquiv hK hP (f := g) (m.isSmooth_webMap k) _).trans (congrArg _ h₃)
  rw [closedImage, LinearMap.comp_apply, LinearMap.comp_apply, h₄,
    I.push_ringEquiv u hF hP m.injective_edge_flagPivot hS, map_smul]
  have h₅ : (∏ i ∈ S, (strandVariable R m.flagPivot.eq_of_right - strandVariable R
      (x := m.flagWeb.left m.flagPivot.vertex) (i := i) fun _ h ↦ m.injective_edge_flagPivot h)) *
        f.ringMap R y = f.ringMap R (E.eval (strandVariable R m.pivot.eq_of_right) * y) := by
    rw [map_mul]
    exact congrArg (· * _) h₁.symm
  rw [h₅, ← u.pull_map_ringEquiv hV hF (f := f) (m.web.isSmooth_fromFlagsAt {m.leftEdge} k)]
  exact congrArg (_ • ·) (FlagTheory.constantTerm_pull (W := m.web) m.leftEdge _)

omit [Finite W.Vertex] in
theorem surjective_ringMap_toWeb : Function.Surjective (m.pivot.toWeb.ringMap R) := fun x ↦ by
  obtain ⟨p, rfl⟩ := Web.surjective_toRing x
  refine ⟨m.web.toRing R ⟨p.1, p.2⟩, ?_⟩
  rw [Hom.ringMap_toRing]
  exact congrArg (m.pivot.web.toRing R) (Subtype.ext (rename_id_apply p.1))

/-- The highest coefficients for both edges, on the rings of open webs. -/
theorem exists_splitImage_eq (hW : W.IsOpen) (hV : m.web.IsOpen) :
    ∃ c : m.web.ring R →+ W.ring R, (∀ s y, c (m.source.ringMap R s * y) = s * c y) ∧
      (∀ j < W.strandSize m.leftEdge m.index, ∀ l < m.leftWeb.strandSize m.rightEdge m.index,
        c (strandVariable R m.pivot.eq_of_left ^ j * strandVariable R m.pivot.eq_of_right ^ l) =
          if j = W.strandSize m.leftEdge m.index - 1 ∧
            l = m.leftWeb.strandSize m.rightEdge m.index - 1 then 1 else 0) ∧
      ∀ y, u.ringEquiv hW (c y) = T.splitImage W m.leftEdge m.index
        (T.splitImage m.leftWeb m.rightEdge m.index (u.ringEquiv hV y)) := by
  have hL : m.leftWeb.IsOpen := ⟨hW.injective_right, hW.exists_lt⟩
  have hi (j) (hj : m.leftWeb.edge m.leftEdge j = m.leftWeb.edge m.leftEdge m.index) :
      j = m.index := ((W.splitEdge_self_eq_iff _ _).1 hj).resolve_right fun h ↦ h.2.1 rfl
  obtain ⟨c₁, hc₁, hc₁', hc₁''⟩ := u.exists_splitImage_eq hW hL hi
  obtain ⟨c₂, hc₂, hc₂', hc₂''⟩ := u.exists_splitImage_eq hL hV m.pivot.eq_of_right
  refine ⟨c₁.comp c₂, fun s y ↦ ?_, fun j hj l hl ↦ ?_, fun y ↦
    (hc₁'' (c₂ y)).trans (congrArg _ (hc₂'' y))⟩
  · have hs : m.source.ringMap R s = (m.leftWeb.fromSplitOff m.rightEdge m.index).ringMap R
        ((W.fromSplitOff m.leftEdge m.index).ringMap R s) :=
      (W.fromSplitOff m.leftEdge m.index).ringMap_comp _ s
    rw [hs]
    exact (congrArg c₁ (hc₂ _ _)).trans (hc₁ _ _)
  · have hz : strandVariable R m.pivot.eq_of_left =
        (m.leftWeb.fromSplitOff m.rightEdge m.index).ringMap R (strandVariable R hi) :=
      ((m.leftWeb.fromSplitOff m.rightEdge m.index).ringMap_strandVariable hi).symm
    rw [hz, ← map_pow]
    refine (congrArg c₁ ((hc₂ _ _).trans (congrArg (_ * ·) (hc₂' l hl)))).trans ?_
    obtain rfl | hl' := eq_or_ne l (m.leftWeb.strandSize m.rightEdge m.index - 1)
    · rw [if_pos rfl, mul_one]
      exact (hc₁' j hj).trans (if_congr (and_iff_left rfl).symm rfl rfl)
    · rw [if_neg hl', mul_zero, map_zero, if_neg fun h ↦ hl' h.2]

variable [Finite W'.Vertex] [Fintype W'.Edge] (hW : W.IsOpen) (hW' : W'.IsOpen)

/-- The map of a positive letter, between the rings of open webs. -/
def raiseRing : W'.ring R →ₗ[R] W.ring R :=
  (u.ringEquiv hW).symm.toLinearMap ∘ₗ m.raise I ∘ₗ (u.ringEquiv hW').toLinearMap

/-- The map of a positive letter is the product with the class of a closed substack, followed by the
highest coefficient for both edges. -/
theorem exists_raiseRing_eq {S : Finset (Fin N)} (hS : ∀ i, i ∈ S ↔ i ≠ m.index ∧
      W.vertex (m.vertex m.center) i = W.vertex (m.vertex m.center) m.index) :
    ∃ (E : Polynomial (m.web.ring R)) (c : m.web.ring R →+ W.ring R)
      (γ : m.pivot.web.ring R →+ m.web.ring R), SendsRoots (m.web.edgeClass R m.leftEdge) S E ∧
      (∀ s y, c (m.source.ringMap R s * y) = s * c y) ∧
      (∀ j < W.strandSize m.leftEdge m.index, ∀ l < m.leftWeb.strandSize m.rightEdge m.index,
        c (strandVariable R m.pivot.eq_of_left ^ j * strandVariable R m.pivot.eq_of_right ^ l) =
          if j = W.strandSize m.leftEdge m.index - 1 ∧
            l = m.leftWeb.strandSize m.rightEdge m.index - 1 then 1 else 0) ∧
      (∀ y, γ (m.pivot.toWeb.ringMap R y) =
        y * E.eval (strandVariable R m.pivot.eq_of_right)) ∧
      ∀ y, m.raiseRing u I hW hW' y = (-1 : R) ^ S.card • c (γ (m.target.ringMap R y)) := by
  have hV : m.web.IsOpen := ⟨hW.injective_right, hW.exists_lt⟩
  have hK : m.pivot.web.IsOpen := ⟨hW.injective_right, hW.exists_lt⟩
  obtain ⟨E, hE⟩ := exists_sendsRoots (m.web.edgeClass R m.leftEdge) (S := S) fun j l hjl hj ↦ by
    obtain rfl | h := (m.web_edge_eq_iff (.inl rfl)).1 hjl
    · exact hj
    · exact (hS l).2 ⟨h.2.1, (W.vertex_eq_of_left _ _ _ h.2.2).symm.trans ((hS j).1 hj).2⟩
  obtain ⟨c, hc, hc', hc''⟩ := m.exists_splitImage_eq u hW hV
  let γ : m.pivot.web.ring R →ₗ[R] m.web.ring R := (-1 : R) ^ S.card •
    (u.ringEquiv hV).symm.toLinearMap ∘ₗ m.closedImage I ∘ₗ (u.ringEquiv hK).toLinearMap
  refine ⟨E, c, γ.toAddMonoidHom, hE, hc, hc', fun y ↦ ?_, fun y ↦ ?_⟩
  · refine (congrArg ((-1 : R) ^ S.card • (u.ringEquiv hV).symm ·)
      (m.closedImage_ringEquiv u I hV hK hS hE y)).trans ?_
    rw [map_smul, LinearEquiv.symm_apply_apply, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_smul, mul_comm]
  · let t := (u.ringEquiv hV).symm (m.closedImage I (u.ringEquiv hK (m.target.ringMap R y)))
    have ht : m.raiseRing u I hW hW' y = c t := by
      refine (u.ringEquiv hW).symm_apply_eq.2 ?_
      rw [hc'', LinearEquiv.apply_symm_apply, ← u.pull_map_ringEquiv hW' hK]
      exact m.raise_apply I _
    have hγ : γ (m.target.ringMap R y) = (-1 : R) ^ S.card • t := rfl
    refine ht.trans (.trans ?_ (congrArg (fun t ↦ _ • c t) hγ.symm))
    obtain h | h := neg_one_pow_eq_or R S.card <;> simp [h]

/-- The map of a positive letter is linear for the classes that come from both webs. -/
theorem raiseRing_mul {p : W.ring R} {q : W'.ring R}
    (h : m.toOld.ringMap R p = m.target.ringMap R q) (x : W'.ring R) :
    m.raiseRing u I hW hW' (q * x) = p * m.raiseRing u I hW hW' x := by
  classical
  obtain ⟨E, c, γ, -, hc, -, hγ, h'⟩ := m.exists_raiseRing_eq u I hW hW'
    (S := Finset.univ.filter fun i ↦ i ≠ m.index ∧
      W.vertex (m.vertex m.center) i = W.vertex (m.vertex m.center) m.index) (by simp)
  obtain ⟨y, hy⟩ := m.surjective_ringMap_toWeb (m.target.ringMap R x)
  have hp : m.target.ringMap R (q * x) = m.pivot.toWeb.ringMap R (m.source.ringMap R p * y) := by
    rw [map_mul (m.target.ringMap R), map_mul (m.pivot.toWeb.ringMap R), hy, ← h]
    exact congrArg (· * _) (m.source.ringMap_comp m.pivot.toWeb p)
  rw [h', h', hp, hγ, ← hy, hγ, mul_assoc, hc, mul_smul_comm]

/-- **The map of a positive letter** on open webs is the map `M_(i+1) → M_i` of the complex of the
crossing, up to a sign. -/
theorem raiseRing_eq_squareDown {o a b i : ℕ} (ha : i < a) (hb : i < b)
    (hm : (m.index : ℕ) = o + i) (hl : W.strandSize m.leftEdge m.index = a - i)
    (hr : m.leftWeb.strandSize m.rightEdge m.index = b - i)
    (hv : ∀ j, W.vertex (m.vertex m.center) j = W.vertex (m.vertex m.center) m.index ↔
      j ∈ indexRange N (o + i) (o + a + b)) {θ : SquareRing R a b i →ₐ[R] W.ring R}
    (hθ : W.IsCrossing (m.vertex m.center) o (.id R _) θ)
    {θ' : SquareRing R a b (i + 1) →ₐ[R] W'.ring R} (hθ' : W'.IsCrossing m.center o (.id R _) θ')
    (x : SquareRing R a b (i + 1)) : m.raiseRing u I hW hW' (θ' x) =
      (-1 : R) ^ (indexRange N (o + i + 1) (o + a + b)).card • θ (squareDown R ha hb x) := by
  let S := indexRange N (o + i + 1) (o + a + b)
  have hS (j) : j ∈ S ↔ j ≠ m.index ∧
      W.vertex (m.vertex m.center) j = W.vertex (m.vertex m.center) m.index := by
    rw [hv]
    simp [S, indexRange, Fin.ext_iff, hm]
    omega
  obtain ⟨E, c, γ, hE, hc, hc', hγ, h⟩ := m.exists_raiseRing_eq u I hW hW' hS
  have hθ₁ := hθ.ringMap m.source
  have hA := eval_eq_zero_of_sendsRoots m.pivot.eq_of_left hθ₁.leftFirst (by
    simp [indexRange, hm, ha])
  have hC := eval_eq_zero_of_sendsRoots m.pivot.eq_of_right hθ₁.rightFirst (by
    simp [indexRange, hm, hb])
  have hE' := eq_mul_of_sendsRoots m.pivot.eq_of_left hE (hθ₁.leftFirst.mul hθ₁.leftSecond
    (Finset.disjoint_left.2 fun j hj hj' ↦ by simp [indexRange] at hj hj'; omega))
    (fun j ↦ by simp [S, indexRange, Fin.ext_iff, hm]; omega) fun h ↦ ((hS _).1 h).1 rfl
  have hK := (hθ₁.ringMap m.pivot.toWeb).agreeExcept (hθ'.ringMap m.target) ha hb hm
    (fun _ hj ↦ (m.pivot.blocks_vertex_eq_iff.1 hj).resolve_right fun h ↦ h.2.1 rfl)
      m.pivot.eq_of_left m.pivot.eq_of_right
  have hz := m.pivot.toWeb.ringMap_strandVariable (R := R) m.pivot.eq_of_left
  exact (h _).trans (congrArg (_ • ·) (apply_eq_squareDown ha hb θ (m.source.ringMap R)
    (m.pivot.toWeb.ringMap R) hc (fun j hj l hl' ↦ hl ▸ hr ▸ hc' j (hl ▸ hj) l (hr ▸ hl')) hA hC
      (hz ▸ hK) hE'.symm hγ x))

end Web.Move

end WebsterWilliamson
