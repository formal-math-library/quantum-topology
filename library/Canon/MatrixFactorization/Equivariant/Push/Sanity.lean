import Canon.Lemmas.FurtherTheory.OblomkovRozansky.PushAdjunction
import Canon.Lemmas.OblomkovRozansky.UnitLaw
import Canon.MatrixFactorization.Equivariant.Category.Sanity
import Canon.MatrixFactorization.Equivariant.Pullback.Sanity
import Canon.MatrixFactorization.Equivariant.Push
import Canon.OblomkovRozansky.Convolution

/-!
# Tests of the derived quotient by one copy of the Borel subgroup

General laws, among them that the quotient is right adjoint to the pullback and that a constant on
which the torus of the forgotten copy acts by a non-trivial scalar is not in it; the projection of
the space of `Category.Sanity` to a point, where the derived quotient is the space of
torus-invariant forms on the whole space; and the projection `π₁₃ : 𝒳_3 → 𝒳_2` of Oblomkov and
Rozansky, where the line of the middle copy has `(det g₂)⁻¹` in its quotient but no constant, a map
pushes forward to a computed one, and the kernel of the unit gives convolution with the unit back.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace MatrixFactorization.PushSanity

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- Property. The generators of the forgotten copy are odd. -/
theorem sign_push {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}
    (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
    (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
    (w : P.fibreModule X.rep) (V : Finset (Root n 1)) (y : P.fibre.Point) :
    Subtype.val (p := (· ∈ P.fibreModule X.rep)) ((P.pushObj X).sign w) V y =
      (-1 : ℂ) ^ V.card • X.sign (w.1 V y) :=
  rfl

/-- Property. The torus `T_sc` scales each generator of the forgotten copy by `μ⁻¹`. -/
theorem rep_scalars {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}
    (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
    (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z)) (c : ℂˣ × ℂˣ)
    (w : P.fibreModule X.rep) (V : Finset (Root n 1)) (y : P.fibre.Point) :
    Subtype.val (p := (· ∈ P.fibreModule X.rep)) ((P.pushObj X).rep (1, 1, c) w) V y =
      ((c.2 : ℂ)⁻¹ ^ V.card) •
        X.rep (extendHom G n P.copy (1, 1, c))
          (w.1 V ((extendHom G n P.copy (1, 1, c))⁻¹ • y)) :=
  rfl

/-- Property. The total operator is that of the factorization on flattened forms: the
differential `d_ce` of the forgotten copy enters it. -/
theorem total_push {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}
    (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
    (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
    {m : Finset (Root n ℓ) → S.Point → P.fibreModule X.rep}
    (hm : m ∈ S.cochains (P.fibreModule X.rep)) :
    P.flattenFibre X.rep ((P.pushObj X).total m) = X.total (P.flattenFibre X.rep m) :=
  P.flatten_total X hm

/-- Property. The quotient is right adjoint to the pullback: equivariant maps to it are equivariant
maps from the pullback. -/
theorem nonempty_pullback_adj_push {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}
    (P : BorelSpace.Projection S' S) (F : S.Point → ℂ) :
    Nonempty (P.toMorphism.pullback (F := F) ⊣ P.push) :=
  ⟨FurtherTheory.pullbackPushAdjunction P F⟩

/-- Property. The same holds on the homotopy categories. -/
theorem nonempty_pullbackHomotopy_adj_pushHomotopy {S' : BorelSpace G R₀ n (ℓ + 1)}
    {S : BorelSpace G R₀ n ℓ} (P : BorelSpace.Projection S' S) (F : S.Point → ℂ) :
    Nonempty (P.toMorphism.pullbackHomotopy (F := F) ⊣ P.pushHomotopy) :=
  ⟨FurtherTheory.pullbackHomotopyPushAdjunction P F⟩

/-- Property. On flattened forms the push-forward of a map is the map. -/
theorem act_push_map {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}
    (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
    {X Y : MixedFactorization S' fun z => F (P.toMorphism.toFun z)} (f : X ⟶ Y)
    {m : Finset (Root n ℓ) → S.Point → P.fibreModule X.rep}
    (hm : m ∈ S.cochains (P.fibreModule X.rep)) :
    P.flattenFibre Y.rep
        (S.act (P.push.obj X).sign (P.push.obj Y).sign (P.push.map f).field m) =
      S'.act X.sign Y.sign f.field (P.flattenFibre X.rep m) :=
  FurtherTheory.flattenFibre_act_push_map P f hm

/-- Property. On the homotopy categories the quotient keeps the parity of its forms. -/
theorem sign_pushHomotopy {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}
    (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
    (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
    (w : P.fibreModule X.rep) (V : Finset (Root n 1)) (y : P.fibre.Point) :
    Subtype.val (p := (· ∈ P.fibreModule X.rep))
        ((P.pushHomotopy.obj ((CategoryTheory.Quotient.functor _).obj X)).as.sign w) V y =
      (-1 : ℂ) ^ V.card • X.sign (w.1 V y) :=
  rfl

/-- Property. The class of a map goes to the class of the pushed map. -/
theorem map_pushHomotopy {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}
    (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
    {X Y : MixedFactorization S' fun z => F (P.toMorphism.toFun z)} (f : X ⟶ Y) :
    P.pushHomotopy.map ((CategoryTheory.Quotient.functor _).map f) =
      (CategoryTheory.Quotient.functor _).map (P.push.map f) :=
  rfl

/-- Property. The quotient of a pullback keeps the pulled back factorization among the constants
along the fibre: on them the group and the parity are those of the factorization, so the quotient
shifts neither degree nor parity. -/
theorem constant_pullback {S' : BorelSpace G R₀ n (ℓ + 1)}
    {S : BorelSpace G R₀ n ℓ} (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
    (X : MixedFactorization S F) (w : P.fibreModule (P.toMorphism.pullbackObj X).rep)
    (v : X.carrier) (hw : ∀ y, w.1 ∅ y = v) (h : EquivGroup G n ℓ) (y : P.fibre.Point) :
    Subtype.val (p := (· ∈ P.fibreModule (P.toMorphism.pullbackObj X).rep))
        ((P.pushObj (P.toMorphism.pullbackObj X)).rep h w) ∅ y = X.rep h v ∧
      Subtype.val (p := (· ∈ P.fibreModule (P.toMorphism.pullbackObj X).rep))
        ((P.pushObj (P.toMorphism.pullbackObj X)).sign w) ∅ y = X.sign v := by
  constructor
  · show ((h.2.2.2 : ℂ)⁻¹ ^ (∅ : Finset (Root n 1)).card) •
      X.rep (restrictHom G n (Fin.succAboveOrderEmb P.copy) (extendHom G n P.copy h))
        (w.1 ∅ ((extendHom G n P.copy h)⁻¹ • y)) = _
    rw [hw, restrictHom_extendHom, Finset.card_empty, pow_zero, one_smul]
  · show (-1 : ℂ) ^ (∅ : Finset (Root n 1)).card • X.sign (w.1 ∅ y) = _
    rw [hw, Finset.card_empty, pow_zero, one_smul]

/-- Property. On the homotopy categories the constants of a quotient of a pullback keep the
parity of the factorization. -/
theorem constant_pullback_pushHomotopy {S' : BorelSpace G R₀ n (ℓ + 1)}
    {S : BorelSpace G R₀ n ℓ} (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
    (X : MixedFactorization S F) (w : P.fibreModule (P.toMorphism.pullbackObj X).rep)
    (v : X.carrier) (hw : ∀ y, w.1 ∅ y = v) (y : P.fibre.Point) :
    Subtype.val (p := (· ∈ P.fibreModule (P.toMorphism.pullbackObj X).rep))
        ((P.pushHomotopy.obj ((CategoryTheory.Quotient.functor _).obj
          (P.toMorphism.pullbackObj X))).as.sign w) ∅ y = X.sign v :=
  (constant_pullback P X w v hw 1 y).2

/-- If a functional kills the image of the differential in degree zero and is nonzero on a closed
element, then the identity is not homotopic to zero. -/
theorem id_not_homotopic_zero_of_closed {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}
    {X : MixedFactorization S F} {f : X ⟶ X} (hf : f.field = 0) (z : S.Point)
    (φ : X.carrier →ₗ[ℂ] ℂ) (hφ : ∀ u, φ (X.diff ∅ z u) = 0) {v : X.carrier}
    (hv : X.diff ∅ z v = 0) (hv' : φ v ≠ 0) :
    ¬ EquivariantFactorization.homotopic (𝟙 X) f := by
  rintro ⟨h, -, e⟩
  have h1 := congrFun (congrFun (e _ (BorelSpace.const_mem_cochains v)) ∅) z
  rw [EquivariantFactorization.id_field, hf, sub_zero, BorelSpace.act_idField X.sign_sign,
    Forms.single_apply_self] at h1
  simp only [Pi.add_apply, EquivariantFactorization.total, BorelSpace.totalOp,
    PullbackSanity.ce_empty, PullbackSanity.act_empty_apply, Forms.single_apply_self, zero_add,
    hv, map_zero, add_zero] at h1
  exact hv' ((congrArg φ h1).trans (hφ _))

/-- Property. A constant on which the torus of the forgotten copy acts by a scalar other than
one is not in the quotient. -/
theorem constant_eq_zero_of_weight {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}
    (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
    (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
    (c : Fin n → ℂˣ) (r : ℂ) (hr : r ≠ 1) (v : X.carrier)
    (hv : X.rep (strongIncl G n (ℓ + 1) (copyTorus G P.copy c)) v = r • v)
    (w : (P.pushObj X).carrier) (y₀ : P.fibre.Point) (hw : ∀ y, w.1 ∅ y = v) : v = 0 := by
  have h := congrFun (congrFun (w.2.2 c) ∅) y₀
  rw [BorelSpace.Projection.torusAction, hw, hw, hv, Finset.map_empty, monomialWeight_empty,
    MonoidHom.one_apply, Units.val_one, one_smul] at h
  have h' : (r - 1) • v = 0 := by rw [sub_smul, one_smul, h, sub_self]
  exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hr)

/-- Property. The same holds for the quotient on the homotopy categories. -/
theorem constant_eq_zero_of_weight_pushHomotopy {S' : BorelSpace G R₀ n (ℓ + 1)}
    {S : BorelSpace G R₀ n ℓ} (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
    (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
    (c : Fin n → ℂˣ) (r : ℂ) (hr : r ≠ 1) (v : X.carrier)
    (hv : X.rep (strongIncl G n (ℓ + 1) (copyTorus G P.copy c)) v = r • v)
    (w : (P.pushHomotopy.obj ((CategoryTheory.Quotient.functor _).obj X)).as.carrier)
    (y₀ : P.fibre.Point) (hw : ∀ y, w.1 ∅ y = v) : v = 0 :=
  constant_eq_zero_of_weight P X c r hr v hv w y₀ hw

/-- Property. Over a fibre of one point and without roots, nothing is invariant when the torus of
the forgotten copy acts by a scalar other than one, so the quotient is zero. -/
theorem subsingleton_of_weight {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}
    (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
    (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
    (c : Fin n → ℂˣ) (r : ℂ) (hr : r ≠ 1) (hn : n ≤ 1) (hy : Subsingleton P.fibre.Point)
    (hv : ∀ v, X.rep (strongIncl G n (ℓ + 1) (copyTorus G P.copy c)) v = r • v) :
    Subsingleton (P.pushObj X).carrier := by
  have key : ∀ w : P.fibreModule X.rep, w = 0 := fun w => Subtype.ext <| funext fun V =>
    funext fun y => by
      obtain rfl : V = ∅ := Finset.eq_empty_of_forall_notMem fun a _ => by
        have h₁ : (a.row : ℕ) < (a.col : ℕ) := a.row_lt_col
        have h₂ := a.col.isLt
        omega
      have h := congrFun (congrFun (w.2.2 c) ∅) y
      rw [BorelSpace.Projection.torusAction, Finset.map_empty, monomialWeight_empty,
        MonoidHom.one_apply, Units.val_one, one_smul, hv, hy.elim (_ • y) y] at h
      have h' : (r - 1) • w.1 ∅ y = 0 := by rw [sub_smul, one_smul, h, sub_self]
      exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hr)
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- Property. The same holds for the quotient on the homotopy categories. -/
theorem subsingleton_of_weight_pushHomotopy {S' : BorelSpace G R₀ n (ℓ + 1)}
    {S : BorelSpace G R₀ n ℓ} (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
    (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
    (c : Fin n → ℂˣ) (r : ℂ) (hr : r ≠ 1) (hn : n ≤ 1) (hy : Subsingleton P.fibre.Point)
    (hv : ∀ v, X.rep (strongIncl G n (ℓ + 1) (copyTorus G P.copy c)) v = r • v) :
    Subsingleton (P.pushHomotopy.obj ((CategoryTheory.Quotient.functor _).obj X)).as.carrier :=
  subsingleton_of_weight P X c r hr hn hy hv

/-- Homotopic maps agree under a functional that kills the image of the differential, on a
constant that the total operator kills. -/
theorem field_empty_of_homotopic {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}
    {X Y : MixedFactorization S F} {f g : X ⟶ Y}
    (h : EquivariantFactorization.homotopic f g) (z : S.Point) (φ : Y.carrier →ₗ[ℂ] ℂ)
    (hφ : ∀ u, φ (Y.diff ∅ z u) = 0) {v : X.carrier}
    (hv : X.total (Forms.single ∅ fun _ => v) = 0) :
    φ (f.field ∅ z v) = φ (g.field ∅ z v) := by
  obtain ⟨k, -, e⟩ := h
  have h1 := congrFun (congrFun (e _ (BorelSpace.const_mem_cochains v)) ∅) z
  rw [hv, BorelSpace.act_zero, add_zero] at h1
  simp only [EquivariantFactorization.total, BorelSpace.totalOp, Pi.add_apply,
    PullbackSanity.ce_empty, PullbackSanity.act_empty_apply, Forms.single_apply_self, zero_add,
    Pi.sub_apply, LinearMap.sub_apply] at h1
  have h2 := congrArg φ h1
  rw [map_sub, hφ] at h2
  exact sub_eq_zero.1 h2

/-! ### The differential in components -/

section Components

open BorelSpace.Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}
  (P : BorelSpace.Projection S' S) {F : S.Point → ℂ}
  (X : MixedFactorization S' fun z => F (P.toMorphism.toFun z))

/-- At a monomial split at the forgotten copy, a field applied to a constant form on the target
meets only its components that contain the whole monomial of the other copies. -/
theorem act_fibreConst_join (w : P.fibreModule X.rep) (U : Finset (Root n ℓ))
    (V : Finset (Root n 1)) (x : S.Point) (y : P.fibre.Point) :
    S'.act X.sign X.sign X.diff (P.fibreConst X.rep w) (Root.join P.copy U V)
        (P.equiv.symm (x, y)) =
      ∑ A ∈ V.powerset, (Forms.shuffle (Root.join P.copy U A) ((V \ A).map (Root.inner P.copy)) *
          ((-1 : ℂ) ^ ((1 : ℤ) + (Root.join P.copy U A).card)) ^ (V \ A).card) •
        X.diff (Root.join P.copy U A) (P.equiv.symm (x, y)) (w.1 (V \ A) y) := by
  classical
  let e : Finset (Root n 1) ↪ Finset (Root n (ℓ + 1)) :=
    ⟨Root.join P.copy U, fun A B h => by
      simpa only [Root.innerPart_join] using congrArg (Root.innerPart P.copy) h⟩
  have hsub : V.powerset.map e ⊆ (Root.join P.copy U V).powerset := by
    intro T hT
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.1 hT
    exact Finset.mem_powerset.2 (Finset.union_subset_union le_rfl
      (Finset.map_subset_map.2 (Finset.mem_powerset.1 hA)))
  have hdiff : ∀ A, Root.join P.copy U V \ Root.join P.copy U A =
      (V \ A).map (Root.inner P.copy) := by
    intro A
    ext c
    rcases Root.exists_outer_or_inner P.copy c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · simp [Root.outer_mem_join, fun b : Root n 1 => (Root.outer_ne_inner P.copy a b).symm]
    · rw [Finset.mem_sdiff, Root.inner_mem_join, Root.inner_mem_join, Finset.mem_map',
        Finset.mem_sdiff]
  have hconst : ∀ B : Finset (Root n 1), P.fibreConst X.rep w (B.map (Root.inner P.copy))
      (P.equiv.symm (x, y)) = w.1 B y := by
    intro B
    rw [show B.map (Root.inner P.copy) = Root.join P.copy ∅ B by simp [Root.join],
      fibreConst_join, if_pos rfl]
  rw [BorelSpace.act, Forms.mul, ← Finset.sum_subset hsub, Finset.sum_map]
  · refine Finset.sum_congr rfl fun A _ => ?_
    show Forms.shuffle (Root.join P.copy U A) (Root.join P.copy U V \ Root.join P.copy U A) •
      ((conjParity X.sign X.sign ^ (Root.join P.copy U V \ Root.join P.copy U A).card)
        (X.diff (Root.join P.copy U A) (P.equiv.symm (x, y))))
        (P.fibreConst X.rep w (Root.join P.copy U V \ Root.join P.copy U A)
          (P.equiv.symm (x, y))) = _
    rw [BorelSpace.conjParity_pow_of_parity X.sign_sign X.homogeneous.parity, hdiff,
      Finset.card_map, hconst, LinearMap.smul_apply, mul_smul]
  · intro T hT hT'
    obtain ⟨U', V', h⟩ : ∃ U' V', Root.join P.copy U' V' = Root.join P.copy U V \ T :=
      ⟨_, _, Root.join_parts P.copy _⟩
    rw [← h, fibreConst_join, if_neg, map_zero, smul_zero]
    rintro rfl
    refine hT' (Finset.mem_map.2 ⟨Root.innerPart P.copy T, Finset.mem_powerset.2 fun b hb => ?_,
      ?_⟩)
    · rw [← Root.inner_mem_join P.copy (U := U)]
      exact Finset.mem_powerset.1 hT (Finset.mem_filter.1 hb).2
    · show Root.join P.copy U (Root.innerPart P.copy T) = T
      conv_rhs => rw [← Root.join_parts P.copy T]
      congr 1
      refine (Finset.Subset.antisymm (fun a ha => ?_) fun a ha => ?_).symm
      · exact (Root.outer_mem_join P.copy).1
          (Finset.mem_powerset.1 hT (Finset.mem_filter.1 ha).2)
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_contra hn
        have hmem : Root.outer P.copy a ∈ Root.join P.copy U V \ T :=
          Finset.mem_sdiff.2 ⟨(Root.outer_mem_join P.copy).2 ha, hn⟩
        rw [← h] at hmem
        exact Finset.notMem_empty a ((Root.outer_mem_join P.copy).1 hmem)

/-- Property. The differential of the quotient in the generators of the forgotten copy alone is
`d_ce` of that copy plus the components of the factorization at sets of roots of that copy: the
empty set gives the matrix factorization differential, the others the corrections of that copy. -/
theorem diff_push_forgotten (w : P.fibreModule X.rep) (V : Finset (Root n 1)) (x : S.Point)
    (y : P.fibre.Point) :
    Subtype.val (p := (· ∈ P.fibreModule X.rep)) ((P.pushObj X).diff ∅ x w) V y =
      S'.ceOn X.rep {P.copy} (P.fibreConst X.rep w) (V.map (Root.inner P.copy))
          (P.equiv.symm (x, y)) +
        ∑ A ∈ V.powerset, (Forms.shuffle A (V \ A) *
            ((-1 : ℂ) ^ ((1 : ℤ) + A.card)) ^ (V \ A).card) •
          X.diff (A.map (Root.inner P.copy)) (P.equiv.symm (x, y)) (w.1 (V \ A) y) := by
  have hj : ∀ B : Finset (Root n 1),
      Root.join P.copy (∅ : Finset (Root n ℓ)) B = B.map (Root.inner P.copy) := fun B => by
    simp [Root.join]
  show Root.joinSign P.copy ∅ V •
    (S'.ceOn X.rep {P.copy} (P.fibreConst X.rep w) (Root.join P.copy ∅ V) (P.equiv.symm (x, y)) +
      S'.act X.sign X.sign X.diff (P.fibreConst X.rep w) (Root.join P.copy ∅ V)
        (P.equiv.symm (x, y))) = _
  rw [Root.joinSign_empty, one_smul, act_fibreConst_join P X w ∅ V x y, hj]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [hj, Forms.shuffle_map (Root.mapCopy_strictMono _), Finset.card_map]

/-- Property. In the generators of the other copies the differential of the quotient has no
`d_ce` term: the corrections at sets of roots that meet those copies remain the equivariant
structure of the quotient. -/
theorem diff_push_other (w : P.fibreModule X.rep) {U : Finset (Root n ℓ)} (hU : U ≠ ∅)
    (V : Finset (Root n 1)) (x : S.Point) (y : P.fibre.Point) :
    Subtype.val (p := (· ∈ P.fibreModule X.rep)) ((P.pushObj X).diff U x w) V y =
      Root.joinSign P.copy U V •
        ∑ A ∈ V.powerset,
          (Forms.shuffle (Root.join P.copy U A) ((V \ A).map (Root.inner P.copy)) *
            ((-1 : ℂ) ^ ((1 : ℤ) + (Root.join P.copy U A).card)) ^ (V \ A).card) •
          X.diff (Root.join P.copy U A) (P.equiv.symm (x, y)) (w.1 (V \ A) y) := by
  show Root.joinSign P.copy U V •
    (S'.ceOn X.rep {P.copy} (P.fibreConst X.rep w) (Root.join P.copy U V) (P.equiv.symm (x, y)) +
      S'.act X.sign X.sign X.diff (P.fibreConst X.rep w) (Root.join P.copy U V)
        (P.equiv.symm (x, y))) = _
  rw [act_fibreConst_join P X w U V x y, P.ceOn_copy_fibreConst_join w hU, zero_add]

end Components

/-! ### The quotient to a point -/

open CategorySanity PullbackSanity

/-- A point, with no copy of the Borel subgroup. -/
def pointSpace : BorelSpace Unit R 2 0 where
  Point := Unit
  action := { smul := fun _ _ => (), one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  ring := ⊤
  regular_inv _ _ := Algebra.mem_top
  regular_smul a _ := Subalgebra.algebraMap_mem _ (a ())

/-- The projection of the space of the examples to the point; the fibre is the whole space. -/
def toPoint : BorelSpace.Projection space pointSpace where
  copy := 0
  fibre := space
  equiv :=
    { toFun := fun z => ((), z), invFun := fun p => p.2
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  equiv_smul _ _ := rfl
  ring_iff a := by
    refine ⟨fun h => snd_mem_prodRing h, fun h => ?_⟩
    have key : ∀ f ∈ prodRing pointSpace.ring space.ring,
        (fun z : space.Point => f ((), z)) ∈ space.ring := fun f hf => by
      induction hf using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨a, -, rfl⟩ | ⟨b, hb, rfl⟩
        · exact Subalgebra.algebraMap_mem _ (a ())
        · exact hb
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    exact key _ h

/-- The weight of the first basis vector. -/
abbrev vecObject : MixedFactorization space fun z =>
    (0 : pointSpace.Point → ℂ) (toPoint.toMorphism.toFun z) :=
  constantMixed (entryChar 0) isRegularChar_entry fun t => entryChar_root 0 t

/-- The unit weights. -/
abbrev unitObject : MixedFactorization space fun z =>
    (0 : pointSpace.Point → ℂ) (toPoint.toMorphism.toFun z) :=
  plainMixed

/-- An element of the torus of the copy. -/
abbrev torus (c : Fin 2 → ℂˣ) : H := strongIncl Unit 2 1 (copyTorus Unit (0 : Fin 1) c)

theorem entry_torus (c : Fin 2 → ℂˣ) : (entryChar 0 (torus c) : ℂ) = c 0 := by
  show Matrix.diagonal (fun i => ((Function.update (1 : Fin 1 → Fin 2 → ℂˣ) 0 c 0 i : ℂˣ) : ℂ))
    0 0 = _
  simp

theorem smul_vec_torus (c : Fin 2 → ℂˣ) (y : space.Point) :
    ((torus c)⁻¹ • y).2.2 0 = (c 0 : ℂ)⁻¹ * y.2.2 0 := by
  rw [← map_inv, smul_vec]
  show Matrix.mulVec (Matrix.diagonal fun i =>
    (((Function.update (1 : Fin 1 → Fin 2 → ℂˣ) 0 c 0)⁻¹ i : ℂˣ) : ℂ)) y.2.2 0 = _
  simp [Matrix.mulVec_diagonal]

/-- A form of degree zero. -/
def zeroForm (f : space.Point → ℂ × ℂ) : Finset (Root 2 1) → space.Point → ℂ × ℂ :=
  fun V y => if V = ∅ then f y else 0

theorem zeroForm_empty (f : space.Point → ℂ × ℂ) : zeroForm f ∅ = f :=
  funext fun _ => if_pos rfl

theorem zeroForm_ne {V : Finset (Root 2 1)} (h : V ≠ ∅) (f : space.Point → ℂ × ℂ) :
    zeroForm f V = 0 :=
  funext fun _ => if_neg h

/-- An invariant regular function gives an element of the quotient. -/
theorem zeroForm_mem {χ : H →* ℂˣ} (hχ : IsRegularChar χ)
    (hu : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1) {f : space.Point → ℂ × ℂ}
    (hf : f ∈ regularMaps space.ring (ℂ × ℂ))
    (hinv : ∀ c (y : space.Point), charRep χ χ (torus c) (f ((torus c)⁻¹ • y)) = f y) :
    zeroForm f ∈ toPoint.fibreModule (constantMixed χ hχ hu).rep := by
  refine ⟨fun V => ?_, fun c => funext fun V => funext fun (y : space.Point) => ?_⟩
  · show zeroForm f V ∈ regularMaps space.ring (ℂ × ℂ)
    by_cases h : V = ∅
    · subst h
      rwa [zeroForm_empty]
    · rw [zeroForm_ne h]
      exact Submodule.zero_mem _
  · show (monomialWeight Unit (V.map (Root.inner (0 : Fin 1))) (copyTorus Unit (0 : Fin 1) c) : ℂ) •
      charRep χ χ (torus c) (zeroForm f V ((torus c)⁻¹ • y)) = zeroForm f V y
    by_cases h : V = ∅
    · subst h
      rw [Finset.map_empty, monomialWeight_empty, zeroForm_empty, hinv]
      simp
    · rw [zeroForm_ne h, Pi.zero_apply, map_zero, smul_zero]
      rfl

/-- Example. The coordinate `y ↦ y₀` times the vector of weight the first entry is invariant. -/
theorem coordinate_mem :
    zeroForm (fun y => (1 * y.2.2 0, 0 * y.2.2 0)) ∈ toPoint.fibreModule vecObject.rep := by
  refine zeroForm_mem _ _ ?_ fun c y => ?_
  · have := smul_vec_mem_regularMaps (vec_mem 0) (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ)
    convert this using 1
    funext y
    ext <;> simp
  · rw [charRep_apply, entry_torus, smul_vec_torus]
    ext <;> simp

/-- Example. A constant of that weight is not invariant, hence not in the quotient. -/
theorem constant_notMem :
    zeroForm (fun _ => ((1 : ℂ), (0 : ℂ))) ∉ toPoint.fibreModule vecObject.rep := by
  intro h
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  have h1 : (monomialWeight Unit ((∅ : Finset (Root 2 1)).map (Root.inner (0 : Fin 1)))
      (copyTorus Unit (0 : Fin 1) fun _ => Units.mk0 2 two_ne_zero) : ℂ) *
      ((entryChar 0 (torus fun _ => Units.mk0 2 two_ne_zero) : ℂ) * 1) = 1 :=
    congrArg Prod.fst (congrFun (congrFun (h.2 fun _ => Units.mk0 2 two_ne_zero) ∅) p)
  rw [entry_torus, Finset.map_empty, monomialWeight_empty] at h1
  norm_num at h1

/-- The differential of a quotient to the point of a factorization without differential. -/
theorem diff_toPoint {χ : H →* ℂˣ} (hχ : IsRegularChar χ)
    (hu : ∀ t, χ (rootSubgroup (G := Unit) root t) = 1)
    (u : toPoint.fibreModule (constantMixed χ hχ hu).rep) (y : space.Point) :
    let X : MixedFactorization space fun z =>
        (0 : pointSpace.Point → ℂ) (toPoint.toMorphism.toFun z) := constantMixed χ hχ hu
    Subtype.val (p := (· ∈ toPoint.fibreModule X.rep)) ((toPoint.pushObj X).diff ∅ () u) ∅ y =
        (0 : ℂ × ℂ) ∧
      Subtype.val (p := (· ∈ toPoint.fibreModule X.rep)) ((toPoint.pushObj X).diff ∅ () u) {root}
        y = space.lie (charRep χ χ) root (u.1 ∅) y := by
  intro X
  have hj : ∀ V : Finset (Root 2 1), Root.join (0 : Fin 1) ∅ V = V := fun V => by
    rw [Root.join, Finset.map_empty, Finset.empty_union]
    rcases forms_cases V with rfl | rfl
    · simp
    · rw [Finset.map_singleton, root_eq (Root.inner 0 root)]
  have hc : toPoint.fibreConst X.rep u ∅ = u.1 ∅ := by
    funext z
    have := BorelSpace.Projection.fibreConst_join u ∅ ∅ () z
    rw [if_pos rfl] at this
    exact Eq.trans (by rw [show toPoint.equiv.symm ((), z) = z from rfl,
      show Root.join toPoint.copy ∅ (∅ : Finset (Root 2 1)) = ∅ from hj ∅]) this
  have hd : ∀ (V : Finset (Root 2 1)) (y : space.Point),
      Subtype.val (p := (· ∈ toPoint.fibreModule X.rep)) ((toPoint.pushObj X).diff ∅ () u) V y =
        space.ce X.rep (toPoint.fibreConst X.rep u) V y +
          space.act X.sign X.sign X.diff (toPoint.fibreConst X.rep u) V y := fun V y => by
    show Root.joinSign (0 : Fin 1) (∅ : Finset (Root 2 0)) V •
      (space.ceOn X.rep {0} (toPoint.fibreConst X.rep u) (Root.join (0 : Fin 1) ∅ V) y +
        space.act X.sign X.sign X.diff (toPoint.fibreConst X.rep u) (Root.join (0 : Fin 1) ∅ V) y) = _
    rw [Root.joinSign_empty, one_smul, hj]
    rfl
  have h0 : X.diff ∅ = fun _ => 0 := diff_constantMixed χ hχ hu
  have h1 : X.diff {root} = 0 := diff_constantMixed_root χ hχ hu
  constructor
  · rw [hd, (ce_apply _ _ y).1, act_empty, h0, LinearMap.zero_apply, add_zero]
    rfl
  · rw [hd, (ce_apply _ _ y).2, act_root, h0, h1, hc]
    simp
    rfl

/-- The invariant coordinate, as an element of the quotient. -/
def coordinate : toPoint.fibreModule vecObject.rep := ⟨_, coordinate_mem⟩

/-- Example. The differential `d_ce` enters that of the quotient: the invariant coordinate `y₀`
goes to the one-form `-y₁`, so it is not killed. -/
theorem diff_coordinate (y : space.Point) :
    Subtype.val (p := (· ∈ toPoint.fibreModule vecObject.rep))
        ((toPoint.pushObj vecObject).diff ∅ () coordinate) {root} y =
      (-(1 * y.2.2 1), -(0 * y.2.2 1)) :=
  (diff_toPoint _ _ coordinate y).2.trans (congrFun
    (lie_vec_zero (fun t => ⟨entryChar_root 0 t, entryChar_root 0 t⟩) 1 0) y)

/-- Example. That one-form is odd and has `μ`-weight minus one. -/
theorem one_form_weights :
    let w := (toPoint.pushObj vecObject).diff ∅ () coordinate
    let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (1 : ℂ))
    Subtype.val (p := (· ∈ toPoint.fibreModule vecObject.rep)) ((toPoint.pushObj vecObject).sign w)
        {root} p = ((1 : ℂ), (0 : ℂ)) ∧
      Subtype.val (p := (· ∈ toPoint.fibreModule vecObject.rep))
        ((toPoint.pushObj vecObject).rep (1, 1, 1, Units.mk0 2 two_ne_zero) w) {root} p =
          ((-1 / 2 : ℂ), (0 : ℂ)) := by
  intro w p
  constructor
  · refine (sign_push toPoint vecObject w {root} p).trans ?_
    rw [show w.1 {root} p = _ from diff_coordinate p]
    show (-1 : ℂ) ^ ({root} : Finset (Root 2 1)).card • evenOdd _ = _
    simp [evenOdd, p]
  · refine (rep_scalars toPoint vecObject _ w {root} p).trans ?_
    rw [show ∀ q, w.1 {root} q = _ from diff_coordinate]
    let g : H := extendHom Unit 2 (0 : Fin 1) (1, 1, 1, Units.mk0 2 two_ne_zero)
    have hg : g.2.1 0 = 1 := by simp [g, extendHom]
    have hq : (g⁻¹ • p).2.2 1 = 1 := by
      rw [smul_vec]
      show Matrix.mulVec (((g.2.1 0)⁻¹ : borelSubgroup 2) : GL (Fin 2) ℂ).val p.2.2 1 = 1
      simp [hg, p]
    have he : (entryChar 0 g : ℂ) = 1 := by rw [entryChar_apply, hg]; simp
    show ((Units.mk0 (2 : ℂ) two_ne_zero : ℂ)⁻¹ ^ ({root} : Finset (Root 2 1)).card) •
      charRep (entryChar 0) (entryChar 0) g
        ((-(1 * (g⁻¹ • p).2.2 1), -(0 * (g⁻¹ • p).2.2 1)) : ℂ × ℂ) = _
    rw [charRep_apply, he, hq]
    ext <;> simp
    norm_num

/-- Example. The constants of unit weight are in the quotient. -/
theorem one_mem : zeroForm (fun _ => ((1 : ℂ), (0 : ℂ))) ∈ toPoint.fibreModule unitObject.rep :=
  zeroForm_mem _ _ (const_mem_regularMaps _) fun c y => by
    rw [charRep_apply]
    ext <;> simp

/-- The constant one, as an element of the quotient. -/
def one : toPoint.fibreModule unitObject.rep := ⟨_, one_mem⟩

theorem diff_one : (toPoint.pushObj unitObject).diff ∅ () one = 0 := by
  refine Subtype.ext (funext fun V => funext fun (y : space.Point) => ?_)
  have hd := diff_toPoint (χ := 1) isRegularChar_one (fun _ => rfl) one y
  rcases forms_cases V with rfl | rfl
  · exact hd.1
  · refine hd.2.trans ?_
    rw [show one.1 ∅ = fun _ => ((1 : ℂ), (0 : ℂ)) from zeroForm_empty _]
    exact congrFun (lie_const entryChar_one_root _) y

theorem push_zero_field :
    (toPoint.push.map (nullMap unitObject unitObject)).field = 0 := by
  refine funext fun U => funext fun x => LinearMap.ext fun v => Subtype.ext ?_
  show toPoint.unflatten (space.act unitObject.sign unitObject.sign 0 _) U x = 0
  rw [BorelSpace.zero_act]
  funext V y
  exact smul_zero _

/-- Example. The quotient does not collapse: for the unit weights the identity stays different
from zero in the homotopy category, the constants being invariant and closed. -/
theorem pushHomotopy_id_ne_zero :
    toPoint.pushHomotopy.map ((CategoryTheory.Quotient.functor _).map (𝟙 unitObject)) ≠
      (CategoryTheory.Quotient.functor _).map
        (toPoint.push.map (nullMap unitObject unitObject)) := by
  intro e
  rw [map_pushHomotopy, toPoint.push.map_id] at e
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  let φ : toPoint.fibreModule unitObject.rep →ₗ[ℂ] ℂ :=
    { toFun := fun u => (u.1 ∅ p).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine id_not_homotopic_zero_of_closed (X := toPoint.pushObj unitObject) push_zero_field () φ
    (fun u => congrArg Prod.fst (diff_toPoint (χ := 1) isRegularChar_one (fun _ => rfl) u p).1)
    diff_one ?_ ((Quotient.functor_map_eq_iff _ _ _).1 e)
  show (zeroForm (fun _ => ((1 : ℂ), (0 : ℂ))) ∅ p).1 ≠ 0
  rw [zeroForm_empty]
  exact one_ne_zero

/-- The factorization of zero by the unit differential, as one of a pulled back potential. -/
abbrev unitDiffObject : MixedFactorization space fun z =>
    (0 : pointSpace.Point → ℂ) (toPoint.toMorphism.toFun z) :=
  contractibleMixed

/-- The constants of weight `μ` in the first summand are invariant. -/
theorem first_mem : zeroForm (fun _ => ((1 : ℂ), (0 : ℂ))) ∈
    toPoint.fibreModule unitDiffObject.rep := by
  refine ⟨fun V => ?_, fun c => funext fun V => funext fun (y : space.Point) => ?_⟩
  · show zeroForm _ V ∈ regularMaps space.ring (ℂ × ℂ)
    by_cases h : V = ∅
    · subst h
      rw [zeroForm_empty]
      exact const_mem_regularMaps _
    · rw [zeroForm_ne h]
      exact Submodule.zero_mem _
  · show (monomialWeight Unit (V.map (Root.inner (0 : Fin 1))) (copyTorus Unit (0 : Fin 1) c) : ℂ) •
      charRep muChar 1 (torus c) (zeroForm _ V ((torus c)⁻¹ • y)) = zeroForm _ V y
    by_cases h : V = ∅
    · subst h
      rw [Finset.map_empty, monomialWeight_empty, zeroForm_empty, charRep_apply]
      simp [muChar, torus, strongIncl, copyTorus]
    · rw [zeroForm_ne h, Pi.zero_apply, map_zero, smul_zero]
      rfl

/-- Example. The matrix factorization differential enters that of the quotient with its sign: the
unit differential sends the first constant to the second. -/
theorem diff_unitDiff (y : space.Point) :
    Subtype.val (p := (· ∈ toPoint.fibreModule unitDiffObject.rep))
        ((toPoint.pushObj unitDiffObject).diff ∅ () ⟨_, first_mem⟩) ∅ y =
      ((0 : ℂ), (1 : ℂ)) := by
  refine (diff_push_forgotten toPoint unitDiffObject ⟨_, first_mem⟩ ∅ () y).trans ?_
  rw [Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty, Finset.map_empty,
    Finset.card_empty, pow_zero, mul_one, Forms.shuffle_empty_left, one_smul]
  have hc : space.ceOn unitDiffObject.rep {0}
      (toPoint.fibreConst unitDiffObject.rep ⟨_, first_mem⟩) ∅ y = 0 :=
    (ce_apply unitDiffObject.rep _ y).1
  refine (congrArg (· + _) hc).trans ((zero_add _).trans ?_)
  show Forms.single (∅ : Finset (Root 2 1)) (swapField (fun _ => (1 : ℂ)) 0) ∅ y
    (zeroForm (fun _ => ((1 : ℂ), (0 : ℂ))) ∅ y) = _
  rw [Forms.single_apply_self, zeroForm_empty]
  show ((0 : ℂ) * 0, (1 : ℂ) * 1) = _
  simp

/-- Example. A correction of the forgotten copy enters the differential of the quotient: for the
extension by the unipotent radical a closed constant goes to a nonzero one-form. -/
theorem diff_correction_ne_zero :
    ∃ (X : MixedFactorization space fun z =>
        (0 : pointSpace.Point → ℂ) (toPoint.toMorphism.toFun z))
      (w : toPoint.fibreModule X.rep) (y : space.Point), X.diff ∅ = 0 ∧
      Subtype.val (p := (· ∈ toPoint.fibreModule X.rep)) ((toPoint.pushObj X).diff ∅ () w) {root}
        y ≠ 0 := by
  obtain ⟨Z, e, he, hd⟩ : ∃ (Z : MixedFactorization space fun z =>
      (0 : pointSpace.Point → ℂ) (toPoint.toMorphism.toFun z)) (e : Z.carrier ≃ₗ[ℂ] ℂ × ℂ),
      (∀ h w, e (Z.rep h w) = extensionRep h (e w)) ∧
        ∀ T z w, e (Z.diff T z w) = extensionField T z (e w) := by
    obtain ⟨X, e, he, -, hd⟩ := correction_is_object
    exact ⟨(FurtherNotions.EquivariantSplit.unsplit space _ true).obj X, e, he, hd⟩
  let v : Z.carrier := e.symm ((0 : ℂ), (1 : ℂ))
  have hv : ∀ h, Z.rep h v = v := fun h => e.injective (by
    rw [he, LinearEquiv.apply_symm_apply, charRep_apply]
    simp)
  let m : Finset (Root 2 1) → space.Point → Z.carrier := fun V _ => if V = ∅ then v else 0
  have hm : m ∈ toPoint.fibreModule Z.rep := by
    refine ⟨fun V => const_mem_regularMaps _, fun c => funext fun V => funext fun y => ?_⟩
    show (monomialWeight Unit (V.map (Root.inner (0 : Fin 1))) (copyTorus Unit (0 : Fin 1) c) : ℂ) •
      Z.rep (torus c) (if V = ∅ then v else 0) = if V = ∅ then v else 0
    by_cases h : V = ∅
    · subst h
      simp [hv]
    · simp [h]
  let p : space.Point := ((0 : ℂ), (0 : ℂ), fun _ => (0 : ℂ))
  have hempty : ∀ z, Z.diff ∅ z = 0 := fun z => LinearMap.ext fun u => e.injective (by
    refine (hd ∅ z u).trans ?_
    rw [extensionField, Forms.single_apply_ne (Finset.singleton_ne_empty _).symm]
    simp)
  refine ⟨Z, ⟨m, hm⟩, p, funext hempty, ?_⟩
  rw [diff_push_forgotten toPoint Z ⟨m, hm⟩ {root} () p]
  have hmap : ({root} : Finset (Root 2 1)).map (Root.inner toPoint.copy) = {root} := by
    rw [Finset.map_singleton]
    exact congrArg ({·}) (root_eq _)
  have hc : space.ceOn Z.rep {0} (toPoint.fibreConst Z.rep ⟨m, hm⟩) {root} p = 0 := by
    refine (ce_apply Z.rep _ p).2.trans ?_
    rw [show toPoint.fibreConst Z.rep ⟨m, hm⟩ ∅ = fun _ => v from funext fun z => ?_]
    · have hl : space.lie Z.rep root (fun _ : space.Point => v) = 0 := curveDeriv_eq fun φ => by
        have e1 : (fun t : ℂ => φ (space.mapRep Z.rep (rootSubgroup root t)
            fun _ : space.Point => v)) = fun _ => φ fun _ : space.Point => v :=
          funext fun t => congrArg φ (funext fun z => hv _)
        rw [e1, map_zero]
        exact hasDerivAt_const 0 _
      exact congrFun hl p
    · have h1 := BorelSpace.Projection.fibreConst_join (P := toPoint) (ρ := Z.rep) ⟨m, hm⟩ ∅ ∅
        () z
      rw [if_pos rfl, Root.join, Finset.map_empty, Finset.map_empty, Finset.empty_union] at h1
      exact h1.trans (show m ∅ z = v from if_pos rfl)
  rw [hmap]
  refine ((congrArg (· + _) hc).trans (zero_add _)).trans_ne ?_
  rw [Finset.sum_eq_single ({root} : Finset (Root 2 1)), hmap, Finset.sdiff_self,
    Finset.card_empty, pow_zero, mul_one, Forms.shuffle_empty_right, one_smul]
  rotate_left
  · intro A _ hA
    obtain rfl : A = ∅ := (forms_cases A).resolve_right hA
    rw [Finset.map_empty, hempty, LinearMap.zero_apply, smul_zero]
  · exact fun h => absurd (Finset.mem_powerset.2 le_rfl) h
  intro h0
  have h1 := congrArg Prod.fst ((hd {root} p v).symm.trans ((congrArg e h0).trans (map_zero e)))
  rw [extensionField, Forms.single_apply_self, LinearEquiv.apply_symm_apply] at h1
  exact one_ne_zero (show (1 : ℂ) = 0 from h1)

/-! ### The projection `π₁₃` -/

section Projections

open OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)
open PullbackSanity

/-- The pullback along `π₁₂` of the line of the second copy: the middle copy acts by its
determinant. -/
abbrev middleLine (n : ℕ) : MixedFactorization (configurationSpace n 3) fun z =>
    (0 : (configurationSpace n 2).Point → ℂ) ((proj13 n).toMorphism.toFun z) :=
  (proj12 n).pullbackObj (detLine 1)

/-- The pullback along `π₁₂` of the line of the first copy: the middle copy acts trivially. -/
abbrev leftLine (n : ℕ) : MixedFactorization (configurationSpace n 3) fun z =>
    (0 : (configurationSpace n 2).Point → ℂ) ((proj13 n).toMorphism.toFun z) :=
  (proj12 n).pullbackObj (detLine 0)

/-- The multiplication by `det (g₁⁻¹ g₂)` between them. -/
def kernelMap (n : ℕ) : middleLine n ⟶ leftLine n :=
  (proj12 n).pullback.map detHom

theorem middleLine_torus (c : Fin n → ℂˣ) (v : ℂ) :
    (middleLine n).rep (strongIncl _ n 3 (copyTorus _ (proj13 n).copy c)) v =
      (∏ i, (c i : ℂ)) * v := by
  show borelDet 1 (restrictHom _ n (proj12 n).copies
    (strongIncl _ n 3 (copyTorus _ (proj13 n).copy c))) * v = _
  have h : (proj12 n).copies (1 : Fin 2) = (proj13 n).copy := by
    show (2 : Fin 3).succAbove (1 : Fin 2) = (1 : Fin 3)
    decide
  simp [borelDet, strongIncl, copyTorus, h, Matrix.det_diagonal]

theorem leftLine_torus (c : Fin n → ℂˣ) (v : ℂ) :
    (leftLine n).rep (strongIncl _ n 3 (copyTorus _ (proj13 n).copy c)) v = v := by
  show borelDet 0 (restrictHom _ n (proj12 n).copies
    (strongIncl _ n 3 (copyTorus _ (proj13 n).copy c))) * v = _
  have h : (proj12 n).copies (0 : Fin 2) ≠ (proj13 n).copy := by
    show (2 : Fin 3).succAbove (0 : Fin 2) ≠ (1 : Fin 3)
    decide
  simp [borelDet, strongIncl, copyTorus, Function.update_of_ne h]

/-- A point of the fibre of `π₁₃`. -/
def middlePoint (n : ℕ) : (proj13 n).fibre.Point :=
  (⟨⟨0, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩, rfl⟩ : flagFibre n)

/-- Example. A constant is not in the quotient of the line of the middle copy: the invariants
under the middle torus exclude it. -/
theorem middleLine_no_constant (n : ℕ) :
    ¬ ∃ w : ((proj13 (n + 1)).pushObj (middleLine (n + 1))).carrier,
      ∀ y, w.1 ∅ y = (1 : ℂ) := by
  rintro ⟨w, hw⟩
  refine one_ne_zero (α := ℂ) (constant_eq_zero_of_weight (proj13 (n + 1)) (middleLine (n + 1))
    (fun i => if i = 0 then Units.mk0 2 two_ne_zero else 1) 2 (by norm_num) (1 : ℂ) ?_ w
    (middlePoint _) hw)
  refine (middleLine_torus _ _).trans ?_
  simp [apply_ite (fun u : ℂˣ => (u : ℂ)), Finset.prod_ite_eq']
  exact (mul_one (2 : ℂ)).symm

/-- Example. The inverse determinant of the middle group element, of weight opposite to that of
the line, is in the quotient. -/
theorem middleLine_detInv_mem (n : ℕ) :
    (fun V (y : (proj13 n).fibre.Point) =>
      if V = ∅ then (((y : flagFibre n).1.g 0).val.det)⁻¹ else (0 : ℂ)) ∈
      (proj13 n).fibreModule (middleLine n).rep := by
  refine ⟨fun V => ?_, fun c => funext fun V => funext fun (y : flagFibre n) => ?_⟩
  · by_cases h : V = ∅
    · subst h
      simp only [if_true]
      have hd : (fun y : flagFibre n => ((y.1.g 0).val.det)⁻¹) ∈
          (configRing n 1).map (restrictFlag n) :=
        Subalgebra.mem_map.2 ⟨_, detInv_mem_configRing 0, rfl⟩
      have h1 := smul_vec_mem_regularMaps hd (1 : ℂ)
      simp only [smul_eq_mul, mul_one] at h1
      exact h1
    · simp only [if_neg h]
      exact Submodule.zero_mem _
  · by_cases h : V = ∅
    · subst h
      simp only [BorelSpace.Projection.torusAction, Finset.map_empty, monomialWeight_empty,
        MonoidHom.one_apply, Units.val_one, one_smul, if_true]
      refine (middleLine_torus _ _).trans ?_
      rw [← map_inv]
      show (∏ i, (c i : ℂ)) * ((((restrictHom (GL (Fin n) ℂ) n (innerCopy (1 : Fin 3))
          (strongIncl _ n 3 (copyTorus _ (1 : Fin 3) c)⁻¹) • y.1 : ConfigPoint n 1)).g 0).val.det)⁻¹ =
        ((y.1.g 0).val.det)⁻¹
      have h0 : ∏ i, (c i : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (c i).ne_zero
      simp [smul_g, strongIncl, copyTorus, innerCopy, Matrix.det_diagonal, Matrix.det_mul]
      field_simp
    · simp only [BorelSpace.Projection.torusAction, if_neg h]
      exact (congrArg _ (map_zero _)).trans (smul_zero _)

/-- That form, as an element of the quotient. -/
def detInvElement (n : ℕ) : ((proj13 n).pushObj (middleLine n)).carrier :=
  ⟨_, middleLine_detInv_mem n⟩

/-- Example. The quotient of the line on which the middle copy acts trivially has the constants. -/
theorem leftLine_constant (n : ℕ) :
    ∃ w : ((proj13 n).pushObj (leftLine n)).carrier, ∀ y, w.1 ∅ y = (1 : ℂ) := by
  refine ⟨⟨fun V _ => if V = ∅ then (1 : ℂ) else 0, fun V => const_mem_regularMaps _,
    fun c => funext fun V => funext fun y => ?_⟩, fun y => by
      show (if (∅ : Finset (Root n 1)) = ∅ then (1 : ℂ) else 0) = 1
      rw [if_pos rfl]⟩
  by_cases h : V = ∅
  · subst h
    simp only [BorelSpace.Projection.torusAction, Finset.map_empty, monomialWeight_empty,
      MonoidHom.one_apply, Units.val_one, one_smul]
    exact leftLine_torus c 1
  · have e : (if V = ∅ then (1 : ℂ) else 0) = 0 := if_neg h
    simp only [BorelSpace.Projection.torusAction]
    refine ((congrArg (fun u : ℂ => _ • (leftLine n).rep _ u) e).trans ?_).trans e.symm
    exact (congrArg _ (map_zero ((leftLine n).rep _))).trans (smul_zero _)

theorem pullback_line_rootSubgroup (k : Fin 2) (a : Root n 3) (t : ℂ) (w : ℂ) :
    ((proj12 n).pullRep (detRep k)) (rootSubgroup a t) w = w := by
  show detRep k (restrictHom _ n (proj12 n).copies (rootSubgroup a t)) w = w
  by_cases h : a.copy ∈ Set.range (proj12 n).copies
  · obtain ⟨j, hj⟩ := h
    rw [show a = Root.mapCopy (proj12 n).copies ⟨j, a.row, a.col, a.row_lt_col⟩ from
      Root.ext hj.symm rfl rfl, restrictHom_rootSubgroup_map, detRep_rootSubgroup]
  · rw [restrictHom_rootSubgroup_of_notMem _ h, map_one]
    rfl

theorem diff_line (k : Fin 2) : ((proj12 n).pullbackObj (detLine k)).diff = 0 := by
  show (proj12 n).comap (detLine k).diff = 0
  rw [diff_detLine]
  funext T
  by_cases h : ∃ U : Finset (Root n 2), T = U.map (Root.mapCopy (proj12 n).copies)
  · obtain ⟨U, rfl⟩ := h
    rw [BorelSpace.Morphism.comap, Forms.comap_apply_map]
    rfl
  · push Not at h
    rw [BorelSpace.Morphism.comap, Forms.comap_apply_of_forall_ne _ _ h]
    rfl

theorem det_middle_rootSubgroup (a : Root n 3) (t : ℂ) (z : ConfigPoint n 3) :
    (((rootSubgroup (G := GL (Fin n) ℂ) a t • z : ConfigPoint n 3)).g 1).val.det =
      (z.g 1).val.det := by
  rw [smul_g]
  by_cases h : (1 : Fin 3) = a.copy
  · simp [rootSubgroup, h, Matrix.det_mul, borelTransvection,
      Matrix.det_transvection_of_ne _ _ a.row_lt_col.ne]
  · simp [rootSubgroup, Function.update_of_ne h]

/-- The element `(det g₂)⁻¹` is closed for the whole total operator. -/
theorem total_detInvElement (n : ℕ) :
    ((proj13 n).pushObj (middleLine n)).total (Forms.single ∅ fun _ => detInvElement n) = 0 := by
  refine (proj13 n).flattenFibre_injective (middleLine n).rep ?_
  refine (total_push (proj13 n) (middleLine n) (BorelSpace.const_mem_cochains _)).trans ?_
  have e : (proj13 n).flattenFibre (middleLine n).rep (Forms.single ∅ fun _ => detInvElement n) =
      Forms.single ∅ fun z : (configurationSpace n 3).Point => ((z.g 1).val.det)⁻¹ := by
    funext T z
    obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join (proj13 n).copy U V = T :=
      ⟨_, _, Root.join_parts _ T⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := (proj13 n).equiv.symm.surjective z
    refine (BorelSpace.Projection.fibreConst_join (P := proj13 n) (ρ := (middleLine n).rep)
      (detInvElement n) U V x y).trans ?_
    by_cases hU : U = ∅
    · subst hU
      rw [if_pos rfl]
      by_cases hV : V = ∅
      · subst hV
        rw [Root.join, Finset.map_empty, Finset.map_empty, Finset.union_empty,
          Forms.single_apply_self]
        show (if (∅ : Finset (Root n 1)) = ∅ then ((y.1.g 0).val.det)⁻¹ else 0) = _
        rw [if_pos rfl]
        rfl
      · rw [Forms.single_apply_ne (by simp [Root.join, hV])]
        exact if_neg hV
    · rw [if_neg hU, Forms.single_apply_ne (by simp [Root.join, hU])]
      rfl
  rw [e]
  refine (totalOp_invariant ((proj12 n).pullRep (detRep 1)) LinearMap.id (diff_line 1)
    (pullback_line_rootSubgroup 1) fun a t z => congrArg (·⁻¹)
      (det_middle_rootSubgroup a t z)).trans ?_
  funext T z
  simp [BorelSpace.Projection.flatten]
  exact (smul_zero _).symm

/-- A map of pushed objects applied to a function of degree zero. -/
theorem pushMap_kernelMap (n : ℕ) (x : (configurationSpace n 2).Point)
    (y : (proj13 n).fibre.Point) :
    (((proj13 n).push.map (kernelMap n)).field ∅ x (detInvElement n)).1 ∅ y =
      ((x.g 0).val.det)⁻¹ := by
  show Root.joinSign (proj13 n).copy ∅ ∅ •
    (configurationSpace n 3).act (middleLine n).sign (leftLine n).sign (kernelMap n).field
      ((proj13 n).fibreConst (middleLine n).rep (detInvElement n))
      (Root.join (proj13 n).copy ∅ ∅) ((proj13 n).equiv.symm (x, y)) = _
  have hj : Root.join (proj13 n).copy ∅ (∅ : Finset (Root n 1)) = ∅ := by simp [Root.join]
  rw [Root.joinSign_empty, one_smul, hj, act_empty_apply]
  conv_lhs => arg 2; rw [← hj]
  erw [BorelSpace.Projection.fibreConst_join, if_pos rfl]
  show (kernelMap n).field ∅ ((proj13 n).equiv.symm (x, y)) ((((y : flagFibre n).1.g 0).val.det)⁻¹ : ℂ) = _
  show (proj12 n).comap detHom.field ∅ _ _ = _
  rw [← Finset.map_empty (Root.mapCopy (n := n) (proj12 n).copies), BorelSpace.Morphism.comap,
    Forms.comap_apply_map]
  show detHom.field ∅ ((proj12 n).toFun ((proj13 n).equiv.symm (x, y))) _ = _
  rw [detHom_field]
  show ((x.g 0)⁻¹ * ((y : flagFibre n).1.g 0)).val.det * (((y : flagFibre n).1.g 0).val.det)⁻¹ = _
  have h0 : ((y : flagFibre n).1.g 0).val.det ≠ 0 := (Matrix.isUnits_det_units _).ne_zero
  simp [Matrix.det_mul, Matrix.coe_units_inv, Matrix.det_nonsing_inv]
  field_simp

/-- Example. Whatever map represents the image of `det (g₁⁻¹ g₂)` on the homotopy category, it
sends `(det g₂)⁻¹` to `(det g₁)⁻¹`, constant along the fibre. -/
theorem pushHomotopy_kernelMap (n : ℕ)
    (f : (proj13 n).pushObj (middleLine n) ⟶ (proj13 n).pushObj (leftLine n))
    (hf : (proj13 n).pushHomotopy.map ((CategoryTheory.Quotient.functor _).map (kernelMap n)) =
      (CategoryTheory.Quotient.functor _).map f)
    (x : (configurationSpace n 2).Point) (y : (proj13 n).fibre.Point) :
    (f.field ∅ x (detInvElement n)).1 ∅ y = ((x.g 0).val.det)⁻¹ := by
  rw [map_pushHomotopy] at hf
  let ev : ((proj13 n).pushObj (leftLine n)).carrier →ₗ[ℂ] ℂ :=
    { toFun := fun u => u.1 ∅ y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : ∀ u, ev (((proj13 n).pushObj (leftLine n)).diff ∅ x u) = 0 := fun u => by
    show Root.joinSign (proj13 n).copy ∅ ∅ •
      ((configurationSpace n 3).ceOn (leftLine n).rep {(proj13 n).copy}
          ((proj13 n).fibreConst (leftLine n).rep u) (Root.join (proj13 n).copy ∅ ∅)
          ((proj13 n).equiv.symm (x, y)) +
        (configurationSpace n 3).act (leftLine n).sign (leftLine n).sign (leftLine n).diff
          ((proj13 n).fibreConst (leftLine n).rep u) (Root.join (proj13 n).copy ∅ ∅)
          ((proj13 n).equiv.symm (x, y))) = 0
    rw [Root.joinSign_empty, one_smul, show Root.join (proj13 n).copy ∅
      (∅ : Finset (Root n 1)) = ∅ by simp [Root.join], act_empty_apply, diff_line]
    simp [BorelSpace.ceOn, BorelSpace.bracketForm, Forms.ext_apply]
  exact (field_empty_of_homotopic ((Quotient.functor_map_eq_iff _ _ _).1 hf) x ev hev
    (v := detInvElement n) (total_detInvElement n)).symm.trans (pushMap_kernelMap n x y)

/-- A correction pulled back along a map of spaces, at roots of one of its copies. -/
theorem comap_diff_inner {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n 2}
    {W : Type} [AddCommGroup W] [Module ℂ W] (φ : BorelSpace.Morphism S' S) (d : S.Field W W)
    (k : Fin 2) (j : Fin (ℓ + 1)) (h : φ.copies k = j) (A : Finset (Root n 1)) (z : S'.Point) :
    φ.comap d (A.map (Root.inner j)) z = d (A.map (Root.inner k)) (φ.toFun z) := by
  have e : A.map (Root.inner j) = (A.map (Root.inner k)).map (Root.mapCopy φ.copies) := by
    rw [Finset.map_map]
    congr 1
    exact Function.Embedding.ext fun a => Root.ext h.symm rfl rfl
  rw [e, BorelSpace.Morphism.comap, Forms.comap_apply_map]

/-- A pulled back correction vanishes at roots of a copy outside its image. -/
theorem comap_diff_inner_of_notMem {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n 2}
    {W : Type} [AddCommGroup W] [Module ℂ W] (φ : BorelSpace.Morphism S' S) (d : S.Field W W)
    (j : Fin (ℓ + 1)) (h : j ∉ Set.range φ.copies) {A : Finset (Root n 1)} (hA : A ≠ ∅) :
    φ.comap d (A.map (Root.inner j)) = 0 := by
  rw [BorelSpace.Morphism.comap, Forms.comap_apply_of_forall_ne]
  intro U hU
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hA
  have hm : Root.inner j a ∈ U.map (Root.mapCopy φ.copies) :=
    hU ▸ Finset.mem_map.2 ⟨a, ha, rfl⟩
  obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hm
  exact h ⟨b.copy, congrArg Root.copy hb⟩

variable (n : ℕ) (E E' : MixedFactorization (configurationSpace n 2) (potential n))

/-- Property. At roots of the middle copy the kernel of a convolution has the differentials of
the two factors at no roots, and otherwise the right correction of the first and the left one of
the second. -/
theorem kernel_diff_middle (A : Finset (Root n 1)) (z : (configurationSpace n 3).Point) :
    (convolutionKernel E E').diff (A.map (Root.inner (1 : Fin 3))) z =
      (E.diff (A.map (Root.inner (1 : Fin 2))) ((proj12 n).toFun z)).rTensor E'.carrier +
        TensorProduct.map (E.sign ^ ((1 : ℤ) + A.card).natAbs)
          (E'.diff (A.map (Root.inner (0 : Fin 2))) ((proj23 n).toFun z)) := by
  show ((proj12 n).comap E.diff (A.map (Root.inner (1 : Fin 3))) z).rTensor E'.carrier +
    TensorProduct.map (E.sign ^ ((1 : ℤ) + (A.map (Root.inner (1 : Fin 3))).card).natAbs)
      ((proj23 n).comap E'.diff (A.map (Root.inner (1 : Fin 3))) z) = _
  rw [Finset.card_map, comap_diff_inner (proj12 n) E.diff 1 1 rfl,
    comap_diff_inner (proj23 n) E'.diff 0 1 rfl]

/-- Property. At roots of the outer copies only the left correction of the first factor and the
right one of the second remain. -/
theorem kernel_diff_outer {A : Finset (Root n 1)} (hA : A ≠ ∅)
    (z : (configurationSpace n 3).Point) :
    (convolutionKernel E E').diff (A.map (Root.inner (0 : Fin 3))) z =
        (E.diff (A.map (Root.inner (0 : Fin 2))) ((proj12 n).toFun z)).rTensor E'.carrier ∧
      (convolutionKernel E E').diff (A.map (Root.inner (2 : Fin 3))) z =
        TensorProduct.map (E.sign ^ ((1 : ℤ) + A.card).natAbs)
          (E'.diff (A.map (Root.inner (1 : Fin 2))) ((proj23 n).toFun z)) := by
  constructor
  · show ((proj12 n).comap E.diff _ z).rTensor E'.carrier +
      TensorProduct.map _ ((proj23 n).comap E'.diff _ z) = _
    rw [comap_diff_inner (proj12 n) E.diff 0 0 rfl,
      comap_diff_inner_of_notMem (proj23 n) E'.diff 0 (fun ⟨k, hk⟩ =>
        Fin.succAbove_ne (0 : Fin 3) k hk) hA, Pi.zero_apply]
    exact (congrArg (HAdd.hAdd _) (TensorProduct.map_zero_right _)).trans (add_zero _)
  · show ((proj12 n).comap E.diff _ z).rTensor E'.carrier +
      TensorProduct.map (E.sign ^ ((1 : ℤ) + (A.map (Root.inner (2 : Fin 3))).card).natAbs)
        ((proj23 n).comap E'.diff _ z) = _
    rw [Finset.card_map, comap_diff_inner (proj23 n) E'.diff 1 2 rfl,
      comap_diff_inner_of_notMem (proj12 n) E.diff 2 (fun ⟨k, hk⟩ =>
        Fin.succAbove_ne (2 : Fin 3) k hk) hA, Pi.zero_apply, LinearMap.rTensor_zero, zero_add]

/-- Property. The differential `D⁽²⁾` of a convolution: the Chevalley–Eilenberg differential of
the middle copy, the differentials of both factors, and the two corrections in the middle copy. -/
theorem diff_convolution_middle (x : (configurationSpace n 2).Point)
    (w : (proj13 n).fibreModule (convolutionKernel E E').rep) (V : Finset (Root n 1))
    (y : (proj13 n).fibre.Point) :
    Subtype.val (p := (· ∈ (proj13 n).fibreModule (convolutionKernel E E').rep))
        (((proj13 n).pushObj (convolutionKernel E E')).diff ∅ x w) V y =
      (configurationSpace n 3).ceOn (convolutionKernel E E').rep {1}
          ((proj13 n).fibreConst (convolutionKernel E E').rep w)
          (V.map (Root.inner (1 : Fin 3))) ((proj13 n).equiv.symm (x, y)) +
        ∑ A ∈ V.powerset, (Forms.shuffle A (V \ A) *
            ((-1 : ℂ) ^ ((1 : ℤ) + A.card)) ^ (V \ A).card) •
          (show (convolutionKernel E E').carrier →ₗ[ℂ] (convolutionKernel E E').carrier from
            (E.diff (A.map (Root.inner (1 : Fin 2)))
                ((proj12 n).toFun ((proj13 n).equiv.symm (x, y)))).rTensor E'.carrier +
              TensorProduct.map (E.sign ^ ((1 : ℤ) + A.card).natAbs)
                (E'.diff (A.map (Root.inner (0 : Fin 2)))
                  ((proj23 n).toFun ((proj13 n).equiv.symm (x, y))))) (w.1 (V \ A) y) := by
  refine (diff_push_forgotten (proj13 n) (convolutionKernel E E') w V x y).trans ?_
  refine congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun A _ => ?_)
  exact congrArg (fun f : (convolutionKernel E E').carrier →ₗ[ℂ] (convolutionKernel E E').carrier =>
    _ • f (w.1 (V \ A) y)) (kernel_diff_middle n E E' A _)

/-- Example. With the potential of `𝒳_2`: the quotient along `π₁₃` of the tensor product of the
pullbacks of the unit and of any factorization along `π₁₂` and `π₂₃` is that factorization. -/
theorem push_unit_kernel (n : ℕ) :
    ∃ U : MixedFactorization (configurationSpace n 2) (potential n), IsUnitFactorization U ∧
      ∀ X : MixedFactorization (configurationSpace n 2) (potential n),
        Nonempty ((proj13 n).pushHomotopy.obj
            ((CategoryTheory.Quotient.functor _).obj (convolutionKernel U X)) ≅
          (CategoryTheory.Quotient.functor _).obj X) := by
  obtain ⟨U, hU⟩ := exists_isUnitFactorization n
  obtain ⟨el⟩ := hU.nonempty_leftUnitor
  exact ⟨U, hU, fun X => ⟨el.app ((CategoryTheory.Quotient.functor _).obj X)⟩⟩

end Projections

end MatrixFactorization.PushSanity


end
