import Canon.Other.Proofs.HigherCategory.SegalSpace.Dualizable
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MonoidDuals
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Submonoid.Operations

/-!
# The category of idempotents of a commutative monoid

The idempotent completion of a commutative monoid, seen as a category with one object, is a
symmetric monoidal category; in more dimensions it has identity higher morphisms only. An
idempotent is a retract of the unit, hence its own dual; in two dimensions, when `0` is the only
summand of `0`, a nonzero one is not fully dualisable, as evaluation has no adjoint.
-/

open CategoryTheory Opposite Simplicial

namespace Canon

open MultiSimplicialSpace

namespace IdempotentDuals

/-- A simplex of length `0` as an object. -/
def toObject {n : ℕ} {X : MultiSimplicialSpace (n + 1)} (σ : X.Simplices 0) : X.Object :=
  (X.map (Quiver.Hom.op (X := MultiSimplex.zero (n + 1))
    (Y := (MultiSimplex.cons n).obj (⦋0⦌, MultiSimplex.zero n))
    fun _ ↦ SimplexCategory.const ⦋0⦌ _ 0)).app (op ⦋0⦌) σ

lemma objectSimplex_toObject {n : ℕ} {X : MultiSimplicialSpace (n + 1)} (σ : X.Simplices 0) :
    objectSimplex (toObject σ) (MultiSimplex.zero n) = σ := by
  change (X.map _ ≫ X.map _).app _ σ = σ
  rw [← Functor.map_comp]
  have h : ∀ g : (MultiSimplex.cons n).obj (⦋0⦌, MultiSimplex.zero n) ⟶
      (MultiSimplex.cons n).obj (⦋0⦌, MultiSimplex.zero n), g = 𝟙 _ := fun g ↦
    funext fun i ↦ by
      cases i using Fin.cases <;>
        exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) _) σ)
  rw [← op_comp, h (_ ≫ _), op_id]
  rfl

variable (M : Type) [AddCommMonoid M]

/-- The functors from `[a]` to the category of idempotents of `M`, by their values on all
pairs `i ≤ j`; the value on `(i, i)` is the idempotent at `i`. -/
def chains (a : ℕ) : AddSubmonoid ({q : Fin (a + 1) × Fin (a + 1) // q.1 ≤ q.2} → M) where
  carrier := {w | ∀ i j k (h : i ≤ j) (h' : j ≤ k),
    w ⟨(i, j), h⟩ + w ⟨(j, k), h'⟩ = w ⟨(i, k), h.trans h'⟩}
  zero_mem' _ _ _ _ _ := add_zero 0
  add_mem' {w w'} hw hw' i j k h h' := by
    simp only [Pi.add_apply]
    rw [add_add_add_comm, hw, hw']

variable {M}

/-- Restriction along a map of simplices. -/
def restrict {a b : SimplexCategory} (θ : a ⟶ b) : chains M b.len →+ chains M a.len where
  toFun w := ⟨fun q ↦ w.1 ⟨(θ.toOrderHom q.1.1, θ.toOrderHom q.1.2), θ.toOrderHom.monotone q.2⟩,
    fun _ _ _ h h' ↦ w.2 _ _ _ (θ.toOrderHom.monotone h) (θ.toOrderHom.monotone h')⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma map_fibreSum {N N' : Type} [AddCommMonoid N] [AddCommMonoid N'] (r : N →+ N')
    {m m' : SegalGamma} (f : m ⟶ m') (g : Fin m.card → N) (j : Fin m'.card) :
    r (fibreSum f g j) = fibreSum f (fun i ↦ r (g i)) j := by
  simp [fibreSum, map_sum, apply_ite r]

variable {n : ℕ}

variable (M) in
/-- The diagram of the category of idempotents of `M`, constant in all directions after the
first. -/
def gammaSpace (n : ℕ) : GammaSpace (n + 1) where
  obj p := discreteSSet (Fin p.1.card → chains M (p.2.unop ⟨0, n.succ_pos⟩).len)
  map {p q} φ := (Functor.const SimplexCategoryᵒᵖ).map
    (↾fun g ↦ fibreSum φ.1 fun i ↦ restrict (φ.2.unop ⟨0, n.succ_pos⟩) (g i))
  map_id p := by
    refine Eq.trans (congrArg _ ?_) ((Functor.const SimplexCategoryᵒᵖ).map_id _)
    refine ConcreteCategory.hom_ext _ _ fun g ↦ ?_
    exact fibreSum_id (m := p.1) g
  map_comp {p q r} φ ψ := by
    refine Eq.trans (congrArg _ ?_) ((Functor.const SimplexCategoryᵒᵖ).map_comp _ _)
    refine ConcreteCategory.hom_ext _ _ fun g ↦ ?_
    refine (fibreSum_comp φ.1 ψ.1 _).trans (congrArg (fibreSum ψ.1) (funext fun j ↦ ?_))
    exact (map_fibreSum (restrict (ψ.2.unop 0)) φ.1
      (fun i ↦ restrict (φ.2.unop ⟨0, n.succ_pos⟩) (g i)) j).symm

/-- The object given by an idempotent. -/
def idempotent (p : M) (hp : p + p = p) : (gammaSpace M n).Object :=
  show Fin 1 → chains M 0 from fun _ ↦ ⟨fun _ ↦ p, fun _ _ _ _ _ ↦ hp⟩

/-- The idempotent of an object. -/
def objectValue (x : (gammaSpace M n).Object) : M :=
  ((show Fin 1 → chains M 0 from x) 0).1 ⟨(0, 0), le_rfl⟩

/-- The idempotents at the edges of a simplex of the delooping. -/
def value {a : ℕ} (σ : (gammaSpace M n).deloop.Simplices a) (l : Fin a) : M :=
  ((show Fin a → chains M 0 from σ) l).1 ⟨(0, 0), le_rfl⟩

lemma value_face {a : ℕ} (i : Fin (a + 2)) (σ : (gammaSpace M n).deloop.Simplices (a + 1))
    (j : Fin a) :
    value (face i σ) j = ∑ l : Fin (a + 1),
      if SegalGamma.Covers (SimplexCategory.δ i) j l then value σ l else 0 := by
  let e : chains M 0 →+ M :=
    { toFun := fun w ↦ w.1 ⟨(0, 0), le_rfl⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine (map_fibreSum e (SegalGamma.ofSimplexHom (SimplexCategory.δ i))
    (fun l ↦ (show Fin (a + 1) → chains M 0 from σ) l) j).trans ?_
  exact Finset.sum_congr rfl fun l _ ↦
    if_congr (SegalGamma.ofSimplexHom_eq_some_iff (SimplexCategory.δ i) l j) rfl rfl

lemma value_identity (x : (gammaSpace M n).deloop.Object) (l : Fin 1) :
    value (identity x).1 l = 0 := by
  have key : ∀ (φ : SegalGamma.mk 0 ⟶ SegalGamma.mk 1) (g : Fin 0 → chains M 0),
      fibreSum φ g l = 0 := fun _ _ ↦ Finset.sum_eq_zero fun (i : Fin 0) _ ↦ i.elim0
  have := key (SegalGamma.ofSimplexHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
    fun i ↦ restrict (M := M) (𝟙 ⦋0⦌) ((show Fin 0 → chains M 0 from x) i)
  exact congrArg (fun w : chains M 0 ↦ w.1 ⟨(0, 0), le_rfl⟩) this

lemma value_objectSimplex {x : (gammaSpace M n).deloop.Object}
    (z : (MultiSimplicialSpace.Hom x x).Object) :
    ((show Fin 1 → chains M 0 from (objectSimplex z (MultiSimplex.zero n)).1) 0).1
      ⟨(0, 0), le_rfl⟩ =
      value z.1 0 := by
  have hid : SegalGamma.ofSimplexHom (𝟙 (⦋1⦌ : SimplexCategory)) = 𝟙 (SegalGamma.mk 1) :=
    SegalGamma.ofSimplex.map_id (op ⦋1⦌)
  have key : ∀ (g : Fin 1 → chains M 0),
      fibreSum (SegalGamma.ofSimplexHom (𝟙 (⦋1⦌ : SimplexCategory))) g (0 : Fin 1) = g 0 :=
    fun g ↦ by rw [hid]; exact congrFun (fibreSum_id (m := SegalGamma.mk 1) g) 0
  have e := congrArg (fun w : chains M 0 ↦ w.1 ⟨(0, 0), le_rfl⟩)
    (key fun l ↦ restrict (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) ((show Fin 1 → chains M 0 from z.1) l))
  exact e

lemma value_objectSimplex_one {x : (gammaSpace M 1).deloop.Object}
    (z : (MultiSimplicialSpace.Hom x x).Object) :
    value (M := M) (n := 1) (objectSimplex z (MultiSimplex.zero 1)).1 0 =
      value (n := 1) z.1 0 :=
  value_objectSimplex (n := 1) z

lemma level_map_apply {k k' : (MultiSimplex (n + 1))ᵒᵖ} (g : k ⟶ k')
    (w : Fin 1 → chains M (k.unop ⟨0, n.succ_pos⟩).len) :
    (show Fin 1 → chains M (k'.unop ⟨0, n.succ_pos⟩).len from
      (((gammaSpace M n).level 1).map g).app (op ⦋0⦌) w) 0 =
        restrict (g.unop ⟨0, n.succ_pos⟩) (w 0) :=
  congrFun (fibreSum_id (m := SegalGamma.mk 1) fun l :
    Fin 1 ↦ restrict (g.unop ⟨0, n.succ_pos⟩) (w l)) 0

/-- The values of an arrow of the underlying category. -/
def arrowValue (U : ((gammaSpace M n).level 1).Simplices 1) (i j : Fin 2) (h : i ≤ j) : M :=
  ((show Fin 1 → chains M 1 from U) 0).1 ⟨(i, j), h⟩

lemma value_level_map {a b : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (σ : ((gammaSpace M n).level 1).Simplices a) (i j : Fin (b + 1)) (h : i ≤ j) :
    ((show Fin 1 → chains M b from
        Object.map (((gammaSpace M n).level 1).slice.map θ.op) σ) 0).1 ⟨(i, j), h⟩ =
      ((show Fin 1 → chains M a from σ) 0).1
        ⟨(θ.toOrderHom i, θ.toOrderHom j), θ.toOrderHom.monotone h⟩ :=
  congrArg (fun w : chains M b ↦ w.1 ⟨(i, j), h⟩)
    (congrFun (fibreSum_id (m := SegalGamma.mk 1)
      fun l : Fin 1 ↦ restrict θ ((show Fin 1 → chains M a from σ) l)) (0 : Fin 1))

/-- In the category of idempotents of a monoid without units other than `0`, only `0` is fully
dualisable. -/
theorem objectValue_eq_zero_of_isFullyDualizable (hM : ∀ a b : M, a + b = 0 → a = 0)
    (x : (gammaSpace M 1).Object) (h : (gammaSpace M 1).IsFullyDualizable x) :
      objectValue x = 0 := by
  obtain ⟨-, A', j, D, F, y, hj, -, -, ⟨D', k, hk, -, hd, ha⟩, e⟩ := h
  have hA : ∀ p, ∃ S : Type, (gammaSpace M 1).obj p = discreteSSet S := fun _ ↦ ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := exists_extension_of_discrete hA hj (𝟙 (gammaSpace M 1))
  obtain ⟨G, hG⟩ := exists_extension_of_discrete hA hk (F ≫ r)
  let p : SegalGamma × (MultiSimplex 2)ᵒᵖ := (SegalGamma.mk 1, op (MultiSimplex.zero 2))
  have hy : (G.app p).app (op ⦋0⦌) ((k.app p).app (op ⦋0⦌) y) = x := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hG p) _) y).trans ?_
    refine (eq_of_π₀_mk_eq (congrArg (SSet.mapπ₀ (r.app p)) e)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hr p) (op ⦋0⦌)) x
  let σ : D'.deloop.Simplices 1 := (k.app p).app (op ⦋0⦌) y
  obtain ⟨g, b, a, β, α, u, v, ⟨h₂, h₀, h₁⟩, -⟩ := (hd _ _ (deloopArrow D' σ)).1
  let R := GammaSpace.deloopMap G
  -- the dual: the values of the object and of its dual add up to the one of their product
  have hxb : objectValue x + value (Object.map (sliceMap R _) g.1) 0 =
      value (Object.map (sliceMap R _) b.1) 0 := by
    have e₂ := congrArg (value · 0)
      ((face_map R 2 β).trans (congrArg (Object.map (sliceMap R _)) h₂))
    have e₀ := congrArg (value · 0)
      ((face_map R 0 β).trans (congrArg (Object.map (sliceMap R _)) h₀))
    have e₁ := congrArg (value · 0)
      ((face_map R 1 β).trans (congrArg (Object.map (sliceMap R _)) h₁))
    simp only [value_face] at e₂ e₀ e₁
    simp [SegalGamma.Covers, SimplexCategory.δ, Fin.succAbove] at e₂ e₀ e₁
    rw [show objectValue x = value (Object.map (sliceMap R _) (deloopArrow D' σ).1) 0 from
      (congrArg objectValue hy).symm, ← e₂, ← e₀, e₁]
  -- the unit, in the underlying category
  let u' := Object.map (mapHom (mapHom R (deloopEnd D' σ) (deloopEnd D' σ)) _ _) u
  let U : ((gammaSpace M 1).level 1).Simplices 1 := u'.1.1
  have hU₀ : arrowValue U 0 0 le_rfl = 0 := by
    refine (value_level_map (SimplexCategory.δ 1) U (0 : Fin 1) (0 : Fin 1) le_rfl).symm.trans ?_
    refine Eq.trans ?_ (value_identity (Object.map R (deloopEnd D' σ)) 0)
    have hs := congrArg Subtype.val (Hom.source_eq u')
    have hi : (Object.map (mapHom R (deloopEnd D' σ) (deloopEnd D' σ))
        (identity (deloopEnd D' σ))).1 = (identity (Object.map R (deloopEnd D' σ))).1 :=
      map_degenerate R (deloopEnd D' σ) ((MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2))
    exact (congrArg (value (n := 1) · 0) hs).trans
      ((value_objectSimplex_one _).trans (congrArg (value (n := 1) · 0) hi))
  have hU₁ : arrowValue U 1 1 le_rfl = value (Object.map (sliceMap R _) b.1) 0 := by
    refine (value_level_map (SimplexCategory.δ 0) U (0 : Fin 1) (0 : Fin 1) le_rfl).symm.trans ?_
    exact (congrArg (fun z ↦ value (n := 1) z.1 0) (Hom.target_eq u')).trans
      (value_objectSimplex_one _)
  -- an adjoint of the unit inverts it
  let L := Functor.whiskerLeft (Prod.sectR (SegalGamma.mk 1) (MultiSimplex 2)ᵒᵖ) G
  let τ : (D'.level 1).Simplices 1 := u.1.1
  let x₁ : (D'.level 1).Object := toObject (face 1 τ)
  let x₀ : (D'.level 1).Object := toObject (face 0 τ)
  obtain ⟨c, hc⟩ := (ha.1 x₁ x₀ (Hom.mkObject τ
    (objectSimplex_toObject _).symm (objectSimplex_toObject _).symm)).1
  obtain ⟨ρ, k₂, k₀, k₁⟩ := exists_composite_of_isAdjointPair L (fun _ ↦ rfl) hc
  have key : arrowValue U 0 1 (Fin.zero_le _) +
      arrowValue (Object.map (sliceMap L _) c.1) 0 1 (Fin.zero_le _) =
        arrowValue (Object.map (sliceMap L _) (identity x₁).1) 0 1 (Fin.zero_le _) := by
    let w := ((show Fin 1 → chains M 2 from ρ) 0)
    have q₂ := (value_level_map (SimplexCategory.δ 2) ρ (0 : Fin 2) 1 (Fin.zero_le _)).symm.trans
      (congrArg (fun z ↦ arrowValue z 0 1 (Fin.zero_le _)) k₂)
    have q₀ := (value_level_map (SimplexCategory.δ 0) ρ (0 : Fin 2) 1 (Fin.zero_le _)).symm.trans
      (congrArg (fun z ↦ arrowValue z 0 1 (Fin.zero_le _)) k₀)
    have q₁ := (value_level_map (SimplexCategory.δ 1) ρ (0 : Fin 2) 1 (Fin.zero_le _)).symm.trans
      (congrArg (fun z ↦ arrowValue z 0 1 (Fin.zero_le _)) k₁)
    exact ((congrArg₂ (· + ·) q₂ q₀).symm.trans (w.2 0 1 2 (by decide) (by decide))).trans q₁
  have hid : arrowValue (Object.map (sliceMap L _) (identity x₁).1) 0 1 (Fin.zero_le _) =
      arrowValue U 0 0 le_rfl := by
    refine Eq.trans (congrArg (fun z ↦ arrowValue (M := M) z 0 1 (Fin.zero_le _))
      (map_degenerate L x₁ ((MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)))) ?_
    have nat : ∀ {k k' : (MultiSimplex 2)ᵒᵖ} (g : k ⟶ k') (w : ((D'.level 1).obj k) _⦋0⦌),
        (L.app k').app _ (((D'.level 1).map g).app _ w) =
          (((gammaSpace M 1).level 1).map g).app _ ((L.app k).app _ w) := fun g w ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (L.naturality g) (op ⦋0⦌)) w
    let c₀ : ((MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)) ⟶ MultiSimplex.zero 2 :=
      MultiSimplex.toZero _
    have e₂ := level_map_apply (M := M) c₀.op
      (show Fin 1 → chains M 0 from Object.map L x₁)
    refine (congrArg (fun w : chains M 1 ↦ w.1 ⟨(0, 1), Fin.zero_le _⟩) e₂).trans ?_
    have e₃ : ((show Fin 1 → chains M 0 from Object.map L x₁) 0).1 ⟨(0, 0), le_rfl⟩ =
        arrowValue U 0 0 le_rfl := by
      have n₁ := congrArg (fun z : Fin 1 → chains M 0 ↦ (z 0).1 ⟨(0, 0), le_rfl⟩)
        (nat (Quiver.Hom.op (X := MultiSimplex.zero 2)
          (Y := (MultiSimplex.cons 1).obj (⦋0⦌, MultiSimplex.zero 1))
          fun _ ↦ SimplexCategory.const ⦋0⦌ _ 0) (face 1 τ))
      refine n₁.trans ?_
      refine (congrArg (fun w : chains M 0 ↦ w.1 ⟨(0, 0), le_rfl⟩) (level_map_apply _ _)).trans ?_
      exact (congrArg (fun z : Fin 1 → chains M 0 ↦ (z 0).1 ⟨(0, 0), le_rfl⟩)
        (face_map L 1 τ).symm).trans
          (value_level_map (SimplexCategory.δ 1) U (0 : Fin 1) (0 : Fin 1) le_rfl)
    exact e₃
  have hU₀₁ := hM _ _ (key.trans (hid.trans hU₀))
  have hU₁₁ : arrowValue U 1 1 le_rfl = 0 := by
    have := ((show Fin 1 → chains M 1 from U) 0).2 0 1 1 (Fin.zero_le _) le_rfl
    rwa [show ((show Fin 1 → chains M 1 from U) 0).1 ⟨(0, 1), Fin.zero_le _⟩ = 0 from hU₀₁,
      zero_add] at this
  exact hM _ _ (hxb.trans (hU₁.symm.trans hU₁₁))

/-- The chain of an arrow `m` from the idempotent `s` to the idempotent `t`. -/
def arrowChain (s m t : M) (hs : s + s = s) (ht : t + t = t) (hsm : s + m = m) (hmt : m + t = m) :
    chains M 1 :=
  ⟨fun q ↦ if q.1.2 = 0 then s else if q.1.1 = 1 then t else m, fun i j k h h' ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
        | exact hs | exact ht | exact hsm | exact hmt
        | exact absurd h (by decide) | exact absurd h' (by decide)⟩

/-- An idempotent at every vertex, with its identities. -/
def constChain (a : ℕ) (p : M) (hp : p + p = p) : chains M a :=
  ⟨fun _ ↦ p, fun _ _ _ _ _ ↦ hp⟩

lemma ofSimplexHom_id (a : ℕ) :
    SegalGamma.ofSimplexHom (𝟙 (⦋a⦌ : SimplexCategory)) = 𝟙 (SegalGamma.mk a) :=
  SegalGamma.ofSimplex.map_id (op ⦋a⦌)

/-- The values of a simplex of the delooping in both directions. -/
def cell {a b : ℕ} (σ : Simplices ((gammaSpace M n).deloop.slice.obj (op ⦋a⦌)) b) (l : Fin a)
    (q : {q : Fin (b + 1) × Fin (b + 1) // q.1 ≤ q.2}) : M :=
  ((show Fin a → chains M b from σ) l).1 q

lemma cell_ext {a b : ℕ} {σ σ' : Simplices ((gammaSpace M n).deloop.slice.obj (op ⦋a⦌)) b}
    (h : ∀ l q, cell σ l q = cell σ' l q) : σ = σ' :=
  funext (f := (show Fin a → chains M b from σ)) fun l ↦ Subtype.ext (funext (h l))

lemma value_ext {a : ℕ} {σ σ' : (gammaSpace M n).deloop.Simplices a}
    (h : ∀ l, value σ l = value σ' l) : σ = σ' :=
  funext (f := (show Fin a → chains M 0 from σ)) fun l ↦ Subtype.ext (funext fun q ↦ by
    obtain ⟨⟨i, j⟩, hij⟩ := q
    fin_cases i; fin_cases j
    exact h l)

lemma cell_face {a b : ℕ} (i : Fin (b + 2))
    (σ : Simplices ((gammaSpace M n).deloop.slice.obj (op ⦋a⦌)) (b + 1)) (l : Fin a)
    (q : {q : Fin (b + 1) × Fin (b + 1) // q.1 ≤ q.2}) :
    cell (face i σ) l q =
      cell σ l ⟨(i.succAbove q.1.1, i.succAbove q.1.2),
        (Fin.strictMono_succAbove i).monotone q.2⟩ := by
  have h : ∀ g : Fin a → chains M b,
      fibreSum (SegalGamma.ofSimplexHom (𝟙 (⦋a⦌ : SimplexCategory))) g l = g l := fun g ↦ by
    rw [ofSimplexHom_id]
    exact congrFun (fibreSum_id (m := SegalGamma.mk a) g) l
  exact congrArg (fun w : chains M b ↦ w.1 q)
    (h fun r ↦ restrict (SimplexCategory.δ i) ((show Fin a → chains M (b + 1) from σ) r))

lemma cell_degenerate {a b : ℕ} (s : (gammaSpace M n).deloop.Simplices a) (l : Fin a)
    (q : {q : Fin (b + 1) × Fin (b + 1) // q.1 ≤ q.2}) :
    ((show Fin a → chains M b from
      degenerate s ((MultiSimplex.cons n).obj (⦋b⦌, MultiSimplex.zero n))) l).1 q =
      value s l := by
  have h : ∀ g : Fin a → chains M b,
      fibreSum (SegalGamma.ofSimplexHom (𝟙 (⦋a⦌ : SimplexCategory))) g l = g l := fun g ↦ by
    rw [ofSimplexHom_id]
    exact congrFun (fibreSum_id (m := SegalGamma.mk a) g) l
  exact congrArg (fun w : chains M b ↦ w.1 q)
    (h fun r ↦ restrict (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) ((show Fin a → chains M 0 from s) r))

lemma cell_horizontalFace {a b : ℕ} (i : Fin (a + 2))
    (σ : Simplices ((gammaSpace M n).deloop.slice.obj (op ⦋a + 1⦌)) b) (l : Fin a)
    (q : {q : Fin (b + 1) × Fin (b + 1) // q.1 ≤ q.2}) :
    cell (horizontalFace i σ) l q =
      ∑ r : Fin (a + 1), if SegalGamma.Covers (SimplexCategory.δ i) l r then cell σ r q else 0 := by
  let e : chains M b →+ M :=
    { toFun := fun w ↦ w.1 q, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine (map_fibreSum e (SegalGamma.ofSimplexHom (SimplexCategory.δ i))
    (fun r ↦ (show Fin (a + 1) → chains M b from σ) r) l).trans ?_
  exact Finset.sum_congr rfl fun r _ ↦
    if_congr (SegalGamma.ofSimplexHom_eq_some_iff (SimplexCategory.δ i) r l) rfl rfl

lemma cell_identityCell {x y : (gammaSpace M n).deloop.Object}
    (f : (MultiSimplicialSpace.Hom x y).Object) (l : Fin 1)
    (q : {q : Fin (1 + 1) × Fin (1 + 1) // q.1 ≤ q.2}) :
    cell (identityCell f) l q = value f.1 l :=
  cell_degenerate f.1 l q

lemma cell_middle (c : Fin 2 → chains M 1) (q : {q : Fin (1 + 1) × Fin (1 + 1) // q.1 ≤ q.2}) :
    cell (horizontalFace 1
      (show Simplices ((gammaSpace M n).deloop.slice.obj (op ⦋2⦌)) 1 from c)) 0 q =
      (c 0).1 q + (c 1).1 q := by
  rw [cell_horizontalFace, Fin.sum_univ_two]
  simp +decide [cell]

/-- Two cells side by side are a prism on the idempotents at their ends. -/
lemma isPrism_mk (c : Fin 2 → chains M 1)
    {A B : Simplices ((gammaSpace M n).deloop.slice.obj (op ⦋1⦌)) 1}
    {s t : (gammaSpace M n).deloop.Simplices 2} (hA : ∀ q, cell A 0 q = (c 0).1 q)
    (hB : ∀ q, cell B 0 q = (c 1).1 q) (hs : ∀ l, value s l = (c l).1 ⟨(0, 0), le_rfl⟩)
    (ht : ∀ l, value t l = (c l).1 ⟨(1, 1), le_rfl⟩) :
    IsPrism (show Simplices ((gammaSpace M n).deloop.slice.obj (op ⦋2⦌)) 1 from c) A B s t := by
  refine ⟨cell_ext (a := 1) (b := 1) fun l q ↦ ?_, cell_ext (a := 1) (b := 1) fun l q ↦ ?_,
    cell_ext (a := 2) (b := 0) fun l q ↦ ?_, cell_ext (a := 2) (b := 0) fun l q ↦ ?_⟩
  · obtain rfl : l = 0 := Subsingleton.elim _ _
    rw [cell_horizontalFace, hA, Fin.sum_univ_two]
    simp +decide [cell]
  · obtain rfl : l = 0 := Subsingleton.elim _ _
    rw [cell_horizontalFace, hB, Fin.sum_univ_two]
    simp +decide [cell]
  · obtain ⟨⟨i, j⟩, hij⟩ := q
    fin_cases i; fin_cases j
    exact (cell_face _ _ _ _).trans ((cell_degenerate _ _ _).trans (hs l)).symm
  · obtain ⟨⟨i, j⟩, hij⟩ := q
    fin_cases i; fin_cases j
    exact (cell_face _ _ _ _).trans ((cell_degenerate _ _ _).trans (ht l)).symm

lemma value_degeneracy {a : ℕ} (i : Fin (a + 1)) (σ : (gammaSpace M n).deloop.Simplices a)
    (j : Fin (a + 1)) :
    value (degeneracy i σ) j = ∑ l : Fin a,
      if SegalGamma.Covers (SimplexCategory.σ i) j l then value σ l else 0 := by
  let e : chains M 0 →+ M :=
    { toFun := fun w ↦ w.1 ⟨(0, 0), le_rfl⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine (map_fibreSum e (SegalGamma.ofSimplexHom (SimplexCategory.σ i))
    (fun l ↦ (show Fin a → chains M 0 from σ) l) j).trans ?_
  exact Finset.sum_congr rfl fun l _ ↦
    if_congr (SegalGamma.ofSimplexHom_eq_some_iff (SimplexCategory.σ i) l j) rfl rfl

lemma face_eq_objectSimplex {x : (gammaSpace M n).deloop.Object} (w : chains M 1) (i : Fin 2)
    (z : (MultiSimplicialSpace.Hom x x).Object)
    (h : w.1 ⟨(i.succAbove 0, i.succAbove 0), le_rfl⟩ = value z.1 0) :
    face i (show Simplices ((gammaSpace M n).deloop.slice.obj (op ⦋1⦌)) 1 from fun _ : Fin 1 ↦ w) =
      (objectSimplex z (MultiSimplex.zero n)).1 :=
  cell_ext (a := 1) (b := 0) fun l q ↦ by
    obtain ⟨⟨j, k⟩, hjk⟩ := q
    fin_cases l; fin_cases j; fin_cases k
    exact (cell_face _ _ _ _).trans (h.trans (value_objectSimplex z).symm)

/-- Every idempotent is its own dual. -/
theorem hasStrictDualsForObjects_gammaSpace : (gammaSpace M n).HasStrictDualsForObjects := by
  intro x y f
  obtain rfl : x = y := funext (f := (show Fin 0 → chains M 0 from x)) fun l ↦ l.elim0
  let p : M := value f.1 0
  have hp : p + p = p := ((show Fin 1 → chains M 0 from f.1) 0).2 0 0 0 le_rfl le_rfl
  let u : (MultiSimplicialSpace.Hom (identity x) f).Object :=
    Hom.mkObject
      ⟨(show Fin 1 → chains M 1 from fun _ ↦
          arrowChain 0 p p (add_zero 0) hp (zero_add p) hp),
        (mem_homSubcomplex_vertex_iff _ _ _ _).2 ⟨funext (α := Fin 0) fun l ↦ l.elim0,
          funext (α := Fin 0) fun l ↦ l.elim0⟩⟩
      (Subtype.ext (face_eq_objectSimplex _ _ _ (value_identity x 0).symm))
      (Subtype.ext (face_eq_objectSimplex _ _ _ rfl))
  let v : (MultiSimplicialSpace.Hom f (identity x)).Object :=
    Hom.mkObject
      ⟨(show Fin 1 → chains M 1 from fun _ ↦
          arrowChain p p 0 hp (add_zero 0) hp (add_zero p)),
        (mem_homSubcomplex_vertex_iff _ _ _ _).2 ⟨funext (α := Fin 0) fun l ↦ l.elim0,
          funext (α := Fin 0) fun l ↦ l.elim0⟩⟩
      (Subtype.ext (face_eq_objectSimplex _ _ _ rfl))
      (Subtype.ext (face_eq_objectSimplex _ _ _ (value_identity x 0).symm))
  let σ₂ : (gammaSpace M n).deloop.Simplices 2 :=
    show Fin 2 → chains M 0 from fun _ ↦ constChain 0 p hp
  let T : (gammaSpace M n).deloop.Simplices 3 :=
    show Fin 3 → chains M 0 from fun _ ↦ constChain 0 p hp
  let ci := constChain 1 p hp
  let cu := arrowChain 0 p p (add_zero 0) hp (zero_add p) hp
  let cv := arrowChain p p 0 hp (add_zero 0) hp (add_zero p)
  have hσ : ∀ l, value σ₂ l = p := fun _ ↦ rfl
  have hT' : ∀ l : Fin 3, value T l = p := fun _ ↦ rfl
  have hs : ∀ i : Fin 3, face i σ₂ = f.1 := fun i ↦ value_ext (a := 1) fun l ↦ by
    rw [value_face, Fin.sum_univ_two, hσ, hσ]
    fin_cases i <;> fin_cases l <;> simp +decide [hp, p]
  have hT : ∀ i : Fin 4, face i T = σ₂ := fun i ↦ value_ext (a := 2) fun l ↦ by
    rw [value_face, Fin.sum_univ_three, hT', hT', hT', hσ]
    fin_cases i <;> fin_cases l <;> simp +decide [hp]
  let U : Simplices ((gammaSpace M n).deloop.slice.obj (op ⦋1⦌)) 1 :=
    ((homι x x).app _).app _ u.1
  let U' : Simplices ((gammaSpace M n).deloop.slice.obj (op ⦋1⦌)) 1 :=
    ((homι x x).app _).app _ v.1
  have hu : ∀ q, cell U 0 q = cu.1 q := fun _ ↦ rfl
  have hv : ∀ q, cell U' 0 q = cv.1 q := fun _ ↦ rfl
  have hi : ∀ q, cell (identityCell f) 0 q = ci.1 q := fun q ↦ cell_identityCell f 0 q
  have h0 : ∀ l, value (degeneracy 0 f.1) l = ![0, p] l := fun l ↦ by
    refine (value_degeneracy _ _ _).trans ((Fin.sum_univ_one _).trans ?_)
    fin_cases l <;> simp +decide [p]
  have h1 : ∀ l, value (degeneracy 1 f.1) l = ![p, 0] l := fun l ↦ by
    refine (value_degeneracy _ _ _).trans ((Fin.sum_univ_one _).trans ?_)
    fin_cases l <;> simp +decide [p]
  have hT₂ : ∀ (i : Fin 4) l, value (face i T) l = p := fun i l ↦
    (congrArg (value · l) (hT i)).trans (hσ l)
  let P : Simplices ((gammaSpace M n).deloop.slice.obj (op ⦋1⦌)) 2 :=
    show Fin 1 → chains M 2 from fun _ ↦ constChain 2 p hp
  have hP : ∀ (c : Fin 2 → chains M 1) (i : Fin 3),
      (∀ q, (c 0).1 q + (c 1).1 q = p) →
      face i P = horizontalFace 1
        (show Simplices ((gammaSpace M n).deloop.slice.obj (op ⦋2⦌)) 1 from c) := fun c i hc ↦
    cell_ext (a := 1) (b := 1) fun l q ↦ by
      obtain rfl : l = 0 := Subsingleton.elim _ _
      exact (cell_face i P 0 q).trans ((cell_middle c q).trans (hc q)).symm
  have hP₁ : face 1 P = ((homι x x).app _).app _ (identity f).1 :=
    cell_ext (a := 1) (b := 1) fun l q ↦ by
      obtain rfl : l = 0 := Subsingleton.elim _ _
      exact (cell_face 1 P 0 q).trans (cell_identityCell f 0 q).symm
  have hcu : ∀ q, cu.1 q + ci.1 q = p := fun q ↦ by
    simp only [cu, ci, arrowChain, constChain]
    split_ifs <;> simp [hp]
  have hcv : ∀ q, cv.1 q + ci.1 q = p := fun q ↦ by
    simp only [cv, ci, arrowChain, constChain]
    split_ifs <;> simp [hp]
  have key : IsAdjointPair f f :=
    ⟨f, f, σ₂, σ₂, u, v, ⟨hs 2, hs 0, hs 1⟩, ⟨hs 2, hs 0, hs 1⟩,
      ⟨T, (show Fin 2 → chains M 1 from ![cu, ci]), (show Fin 2 → chains M 1 from ![ci, cv]),
        hT 3, hT 0,
        isPrism_mk ![cu, ci] hu hi (fun l ↦ (h0 l).trans (by fin_cases l <;> rfl))
          (fun l ↦ (hT₂ 1 l).trans (by fin_cases l <;> rfl)),
        isPrism_mk ![ci, cv] hi hv (fun l ↦ (hT₂ 2 l).trans (by fin_cases l <;> rfl))
          (fun l ↦ (h1 l).trans (by fin_cases l <;> rfl)),
        P, identity f,
        hP ![cu, ci] 2 hcu,
        hP ![ci, cv] 0 (fun q ↦ (add_comm _ _).trans (hcv q)),
        hP₁, rfl⟩,
      ⟨T, (show Fin 2 → chains M 1 from ![ci, cu]), (show Fin 2 → chains M 1 from ![cv, ci]),
        hT 3, hT 0,
        isPrism_mk ![ci, cu] hi hu (fun l ↦ (h1 l).trans (by fin_cases l <;> rfl))
          (fun l ↦ (hT₂ 2 l).trans (by fin_cases l <;> rfl)),
        isPrism_mk ![cv, ci] hv hi (fun l ↦ (hT₂ 1 l).trans (by fin_cases l <;> rfl))
          (fun l ↦ (h0 l).trans (by fin_cases l <;> rfl)),
        P, identity f,
        hP ![ci, cu] 2 (fun q ↦ (add_comm _ _).trans (hcu q)),
        hP ![cv, ci] 0 hcv,
        hP₁, rfl⟩⟩
  exact ⟨⟨f, key⟩, f, key⟩

end IdempotentDuals

end Canon
