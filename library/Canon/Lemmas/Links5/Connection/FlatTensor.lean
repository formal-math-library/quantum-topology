import Canon.Lemmas.Published5.ProductStrings
import Canon.Published5.FlatField

/-!
# Products of flat fields

Flat fields can be composed and put beside the identity of another connection. They multiply open
strings accordingly.

## Main definitions

* `Links5.idFlat`, `Links5.compFlat`: the identity and the composites of flat fields.
* `Links5.besideLeft`, `Links5.besideRight`: a flat field beside the identity of a connection.
* `Links5.relabelFlat`: the flat field of a bijection between vertical edges.
* `Links5.assocFlat`, `Links5.unitLeftFlat`, `Links5.unitRightFlat`: the comparison of triple
  products and of products with the trivial connection.

## Main results

* `Links5.comp_mulOpen_toIntertwiner`, `Links5.mulOpen_comp`: flat fields next to products of open
  strings.
* `Links5.mulOpen_mulOpen`, `Links5.unitLeftFlat_mulOpen`, `Links5.unitRightFlat_mulOpen`
-/

open scoped Matrix

noncomputable section

namespace Links5

open Published5 PathSystem

variable {K L M : PointedGraph} {α α' α'' : Connection K L} {β β' : Connection L M}

/-- A flat field in matrix form. -/
def flatField (u : ∀ x z, Matrix (α'.Edge x z) (α.Edge x z) ℂ)
    (h : ∀ x w, whisker (K.Edge x) u w * α.matrix x w = α'.matrix x w * amplify L.Edge (u x) w) :
    FlatField α α' where
  val := u
  flat {x y z w} k m m' l := by
    have h := congrFun (congrFun (h x w) ⟨y, k, m'⟩) ⟨z, m, l⟩
    rw [whisker_mul_apply, mul_amplify_apply] at h
    exact h.symm

theorem FlatField.ext {u v : FlatField α α'} (h : u.val = v.val) : u = v := by
  obtain ⟨u, _⟩ := u
  obtain ⟨v, _⟩ := v
  obtain rfl : u = v := h
  rfl

/-- The identity matrices. -/
def idFlat (α : Connection K L) : FlatField α α :=
  flatField (fun _ _ => 1) fun x w => by
    rw [whisker_one, Matrix.one_mul, amplify_one, Matrix.mul_one]

theorem toIntertwiner_idFlat (α : Connection K L) :
    (idFlat α).toIntertwiner = PathSystem.id α.paths :=
  Subtype.ext <| funext fun _ => funext fun w => whisker_one w

/-- The composite of two flat fields. -/
def compFlat (u : FlatField α α') (v : FlatField α' α'') : FlatField α α'' :=
  flatField (fun x z => v.val x z * u.val x z) fun x w => by
    rw [whisker_mul, Matrix.mul_assoc, u.whisker_mul_matrix, ← Matrix.mul_assoc,
      v.whisker_mul_matrix, Matrix.mul_assoc, amplify_mul]

theorem toIntertwiner_compFlat (u : FlatField α α') (v : FlatField α' α'') :
    (compFlat u v).toIntertwiner = comp v.toIntertwiner u.toIntertwiner :=
  Subtype.ext <| funext fun _ => funext fun w => whisker_mul v.val u.val w

theorem submatrix_mul_submatrix {I I' J N N' : Type} [Fintype I] [Fintype J] (A : Matrix N' I ℂ)
    (B : Matrix I I' ℂ) (e : N → N') (f : J ≃ I) :
    A.submatrix e f * B.submatrix f id = (A * B).submatrix e id :=
  Matrix.submatrix_mul_equiv A B e f id

theorem whisker_whisker {V W X : Type} {P : V → Type} {E : V → W → Type} {F G : W → X → Type}
    [DecidableEq V] [DecidableEq W] [∀ v, DecidableEq (P v)] [∀ v w, DecidableEq (E v w)]
    (u : ∀ w x, Matrix (F w x) (G w x) ℂ) (x : X) :
    whisker P (fun v x => whisker (E v) u x) x =
      (whisker (Prolong P E) u x).submatrix prolongAssoc.symm prolongAssoc.symm := by
  rw [whisker_prolong]
  rfl

theorem prod_matrix (α : Connection K L) (β : Connection L M) (x : K.Vertex) (w : M.Vertex) :
    (α.prod β).matrix x w = (amplify β.Edge (α.matrix x) w *
      exchange (α.Edge x) β.matrix w).submatrix prolongAssoc.symm id :=
  cellMatrix_prod @α.val @β.val x w

theorem besideLeft_flat (α : Connection K L) (u : FlatField β β') (x : K.Vertex) (w : M.Vertex) :
    whisker (K.Edge x) (fun x w => whisker (α.Edge x) u.val w) w *
        (amplify β.Edge (α.matrix x) w * exchange (α.Edge x) β.matrix w).submatrix
          prolongAssoc.symm id =
      (amplify β'.Edge (α.matrix x) w * exchange (α.Edge x) β'.matrix w).submatrix
        prolongAssoc.symm id * amplify M.Edge (whisker (α.Edge x) u.val) w := by
  rw [whisker_whisker, submatrix_mul_submatrix, ← Matrix.mul_assoc, ← amplify_mul_whisker,
    Matrix.mul_assoc, whisker_mul_exchange u.whisker_mul_matrix, ← Matrix.mul_assoc]
  rfl

/-- The identity of a connection above a flat field. -/
def besideLeft (α : Connection K L) (u : FlatField β β') : FlatField (α.prod β) (α.prod β') :=
  flatField (fun x w => whisker (α.Edge x) u.val w) fun x w => by
    have h := besideLeft_flat α u x w
    rw [← prod_matrix, ← prod_matrix] at h
    exact h

theorem whisker_amplify {V W X : Type} {P : V → Type} {E E' : V → W → Type} {F : W → X → Type}
    [DecidableEq V] [DecidableEq W] [∀ v, DecidableEq (P v)] [∀ w x, DecidableEq (F w x)]
    (u : ∀ v w, Matrix (E v w) (E' v w) ℂ) (x : X) :
    whisker P (fun v x => amplify F (u v) x) x =
      (amplify F (whisker P u) x).submatrix prolongAssoc.symm prolongAssoc.symm := by
  rw [amplify_whisker]
  rfl

theorem besideRight_flat (u : FlatField α α') (β : Connection L M) (x : K.Vertex) (w : M.Vertex) :
    whisker (K.Edge x) (fun x w => amplify β.Edge (u.val x) w) w *
        (amplify β.Edge (α.matrix x) w * exchange (α.Edge x) β.matrix w).submatrix
          prolongAssoc.symm id =
      (amplify β.Edge (α'.matrix x) w * exchange (α'.Edge x) β.matrix w).submatrix
        prolongAssoc.symm id * amplify M.Edge (amplify β.Edge (u.val x)) w := by
  rw [whisker_amplify, submatrix_mul_submatrix, ← Matrix.mul_assoc, ← amplify_mul]
  simp only [u.whisker_mul_matrix]
  rw [amplify_mul, Matrix.mul_assoc, amplify_amplify_mul_exchange, ← Matrix.mul_assoc]
  rfl

/-- A flat field above the identity of a connection. -/
def besideRight (u : FlatField α α') (β : Connection L M) : FlatField (α.prod β) (α'.prod β) :=
  flatField (fun x w => amplify β.Edge (u.val x) w) fun x w => by
    have h := besideRight_flat u β x w
    rw [← prod_matrix, ← prod_matrix] at h
    exact h

/-- The flat field of a bijection between the vertical edges of two connections with the same
cells. -/
def relabelFlat (σ : ∀ x z, α.Edge x z ≃ α'.Edge x z)
    (h : ∀ {x y z w} (k : K.Edge x y) (m : α.Edge x z) (m' : α.Edge y w) (l : L.Edge z w),
      α'.val k (σ x z m) (σ y w m') l = α.val k m m' l) : FlatField α α' where
  val x z := Matrix.of fun n m => if σ x z m = n then 1 else 0
  flat {x y z w} k m m' l := by
    obtain ⟨m', rfl⟩ := (σ y w).surjective m'
    simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      (σ y w).injective.eq_iff, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, h]

theorem assoc_val {N : PointedGraph} (α : Connection K L) (β : Connection L M)
    (γ : Connection M N) {x y : K.Vertex} {z w : N.Vertex} (k : K.Edge x y)
    (m : ((α.prod β).prod γ).Edge x z) (m' : ((α.prod β).prod γ).Edge y w) (l : N.Edge z w) :
    (α.prod (β.prod γ)).val k (prolongAssoc m) (prolongAssoc m') l =
      ((α.prod β).prod γ).val k m m' l := by
  show ∑ h, α.val k _ _ h * ∑ h', β.val h _ _ h' * γ.val h' _ _ l =
    ∑ h', (∑ h, α.val k _ _ h * β.val h _ _ h') * γ.val h' _ _ l
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => (mul_assoc _ _ _).symm

/-- The two ways to take three vertical edges together. -/
def assocFlat {N : PointedGraph} (α : Connection K L) (β : Connection L M) (γ : Connection M N) :
    FlatField ((α.prod β).prod γ) (α.prod (β.prod γ)) :=
  relabelFlat (fun _ _ => prolongAssoc) (assoc_val α β γ)

theorem unit_left_val (α : Connection K L) {x y : K.Vertex} {z w : L.Vertex} (k : K.Edge x y)
    (m : ((Connection.one K).prod α).Edge x z) (m' : ((Connection.one K).prod α).Edge y w)
    (l : L.Edge z w) : α.val k (reflProlong α.Edge x z m) (reflProlong α.Edge y w m') l =
      ((Connection.one K).prod α).val k m m' l := by
  obtain ⟨_, ⟨rfl⟩, m⟩ := m
  obtain ⟨_, ⟨rfl⟩, m'⟩ := m'
  show α.val k m m' l = ∑ h, (if k = h then 1 else 0) * α.val h m m' l
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- A trivial vertical edge above a vertical edge may be left out. -/
def unitLeftFlat (α : Connection K L) : FlatField ((Connection.one K).prod α) α :=
  relabelFlat (fun x w => reflProlong α.Edge x w) (unit_left_val α)

theorem unit_right_val (α : Connection K L) {x y : K.Vertex} {z w : L.Vertex} (k : K.Edge x y)
    (m : (α.prod (Connection.one L)).Edge x z) (m' : (α.prod (Connection.one L)).Edge y w)
    (l : L.Edge z w) : α.val k (prolongRefl (α.Edge x) z m) (prolongRefl (α.Edge y) w m') l =
      (α.prod (Connection.one L)).val k m m' l := by
  obtain ⟨_, m, ⟨rfl⟩⟩ := m
  obtain ⟨_, m', ⟨rfl⟩⟩ := m'
  show α.val k m m' l = ∑ h, α.val k m m' h * (if h = l then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A trivial vertical edge below a vertical edge may be left out. -/
def unitRightFlat (α : Connection K L) : FlatField (α.prod (Connection.one L)) α :=
  relabelFlat (fun x w => prolongRefl (α.Edge x) w) (unit_right_val α)

theorem whisker_relabelFlat_mul {σ : ∀ x z, α.Edge x z ≃ α'.Edge x z}
    (h : ∀ {x y z w} (k : K.Edge x y) (m : α.Edge x z) (m' : α.Edge y w) (l : L.Edge z w),
      α'.val k (σ x z m) (σ y w m') l = α.val k m m' l) {P : K.Vertex → Type}
    [∀ v, DecidableEq (P v)] [∀ v, Fintype (P v)] {Y : Type} {w : L.Vertex}
    (A : Matrix (Prolong P α.Edge w) Y ℂ) : whisker P (relabelFlat σ h).val w * A =
      A.submatrix (fun p => ⟨p.1, p.2.1, (σ p.1 w).symm p.2.2⟩) id := by
  ext ⟨v, p, e⟩ j
  obtain ⟨e, rfl⟩ := (σ v w).surjective e
  rw [whisker_mul_apply]
  show ∑ f, (if σ v w f = σ v w e then 1 else 0) * A ⟨v, p, f⟩ j =
    A ⟨v, p, (σ v w).symm (σ v w e)⟩ j
  simp only [ite_mul, one_mul, zero_mul, (σ v w).injective.eq_iff, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Equiv.symm_apply_apply]

/-! ### Flat fields next to open strings -/

open Connection

theorem comp_mulOpen_toIntertwiner (x : L.paths.intertwiners α.paths) (u : FlatField β β') :
    comp (mulOpen β' x) u.toIntertwiner =
      comp (besideLeft α u).toIntertwiner (mulOpen β x) :=
  Subtype.ext <| funext fun n => funext fun w => by
    have h : ∀ X : ∀ w, Matrix (Prolong (K.Path n) α.Edge w) (L.Path n w) ℂ,
        (amplify β'.Edge X w).submatrix prolongAssoc.symm id * whisker (L.Path n) u.val w =
          whisker (K.Path n) (fun x w => whisker (α.Edge x) u.val w) w *
            (amplify β.Edge X w).submatrix prolongAssoc.symm id := fun X => by
      rw [whisker_whisker, submatrix_mul_submatrix, submatrix_mul_right, amplify_mul_whisker]
    exact h (x.1 n)

theorem mulOpen_comp (u : FlatField α α') (x : L.paths.intertwiners α.paths) :
    mulOpen β (comp u.toIntertwiner x) = comp (besideRight u β).toIntertwiner (mulOpen β x) :=
  Subtype.ext <| funext fun n => funext fun w => by
    have h : ∀ X : ∀ w, Matrix (Prolong (K.Path n) α.Edge w) (L.Path n w) ℂ,
        (amplify β.Edge (fun w => whisker (K.Path n) u.val w * X w) w).submatrix
          prolongAssoc.symm id = whisker (K.Path n) (fun x w => amplify β.Edge (u.val x) w) w *
            (amplify β.Edge X w).submatrix prolongAssoc.symm id := fun X => by
      rw [whisker_amplify, submatrix_mul_submatrix, amplify_mul]
    exact h (x.1 n)

theorem amplify_mul_submatrix {V W X Y : Type} {P : V → Type} {Q : W → Type} {R : X → Type}
    {E : V → W → Type} {F : W → X → Type} {G : X → Y → Type} [DecidableEq V] [DecidableEq W]
    [Fintype W] [DecidableEq X] [Fintype X] [∀ w, Fintype (Q w)] [∀ w x, Fintype (F w x)]
    [∀ w x, DecidableEq (F w x)] [∀ x y, Fintype (G x y)] [∀ x y, DecidableEq (G x y)]
    (A : ∀ w, Matrix (Prolong P E w) (Q w) ℂ) (B : ∀ x, Matrix (Prolong Q F x) (R x) ℂ) (y : Y) :
    ((amplify G (fun x => (amplify F A x).submatrix prolongAssoc.symm id * B x) y).submatrix
        prolongAssoc.symm id).submatrix (fun p : Prolong P (fun v => Prolong (E v) fun w =>
          Prolong (F w) G) y => (⟨p.1, p.2.1, prolongAssoc.symm p.2.2⟩ : Prolong P (fun v =>
            Prolong (Prolong (E v) F) G) y)) id =
      (amplify (fun w => Prolong (F w) G) A y).submatrix prolongAssoc.symm id *
        (amplify G B y).submatrix prolongAssoc.symm id := by
  have h : amplify G (fun x => (amplify F A x).submatrix prolongAssoc.symm id) y = _ :=
    amplify_submatrix (E := G) (amplify F A) (fun _ => (prolongAssoc (P := P) (E := E)).symm)
      (fun _ => Equiv.refl _) y
  rw [amplify_mul, h, amplify_amplify, Matrix.submatrix_submatrix]
  exact (submatrix_mul_submatrix ((amplify (fun w => Prolong (F w) G) A y).submatrix
    prolongAssoc.symm (prolongAssoc (P := Q))) (amplify G B y) id prolongAssoc.symm).symm

/-- Open strings of a triple product. -/
theorem mulOpen_mulOpen {N : PointedGraph} {γ : Connection M N} (x : L.paths.intertwiners α.paths)
    (y : M.paths.intertwiners β.paths) :
    comp (assocFlat α β γ).toIntertwiner (mulOpen γ (comp (mulOpen β x) y)) =
      comp (mulOpen (β.prod γ) x) (mulOpen γ y) :=
  Subtype.ext <| funext fun n => funext fun v =>
    (whisker_relabelFlat_mul (assoc_val α β γ) _).trans
      (amplify_mul_submatrix (F := β.Edge) (G := γ.Edge) (x.1 n) (y.1 n) v)

theorem amplify_refl_submatrix {V W : Type} {P Q : V → Type} {E : V → W → Type} [DecidableEq V]
    [∀ v, DecidableEq (P v)] [∀ v, Fintype (P v)] [∀ v w, DecidableEq (E v w)]
    (a : ∀ v, Matrix (P v) (Q v) ℂ) (w : W) :
    ((amplify E (fun v => (1 : Matrix (P v) (P v) ℂ).submatrix (prolongRefl P v) id * a v)
      w).submatrix prolongAssoc.symm id).submatrix (fun p : Prolong P E w => (⟨p.1, p.2.1,
        (reflProlong E p.1 w).symm p.2.2⟩ : Prolong P (fun v => Prolong (fun u => PLift (v = u)) E)
          w)) id = amplify E a w := by
  have h : amplify E (fun v => (a v).submatrix (prolongRefl P v) id) w = _ :=
    amplify_submatrix (E := E) a (prolongRefl P) (fun _ => Equiv.refl _) w
  simp only [submatrix_mul_right, Matrix.one_mul]
  rw [h]
  rfl

theorem unitLeftFlat_mulOpen (a : K.Strings) :
    comp (unitLeftFlat α).toIntertwiner (mulOpen α (comp (unitOpen K) a)) = α.leftMul a :=
  Subtype.ext <| funext fun n => funext fun v =>
    (whisker_relabelFlat_mul (unit_left_val α) _).trans
      (amplify_refl_submatrix (P := K.Path n) (E := α.Edge) (a.1 n) v)

theorem amplify_refl_mul {V W : Type} {P : V → Type} {Q : W → Type} {E : V → W → Type}
    [DecidableEq W] [Fintype W] [∀ w, DecidableEq (Q w)] [∀ w, Fintype (Q w)]
    (a : ∀ w, Matrix (Prolong P E w) (Q w) ℂ) (w : W) :
    ((amplify (fun v w => PLift (v = w)) a w).submatrix prolongAssoc.symm id *
      (1 : Matrix (Q w) (Q w) ℂ).submatrix (prolongRefl Q w) id).submatrix (fun p : Prolong P E w =>
        (⟨p.1, p.2.1, (prolongRefl (E p.1) w).symm p.2.2⟩ : Prolong P (fun v => Prolong (E v)
          fun v w => PLift (v = w)) w)) id = a w := by
  have h := submatrix_mul_submatrix ((a w).submatrix (prolongRefl (Prolong P E) w) id)
    (1 : Matrix (Q w) (Q w) ℂ) prolongAssoc.symm (prolongRefl Q w)
  rw [Matrix.mul_one] at h
  rw [amplify_refl]
  exact congrArg (fun A : Matrix (Prolong P (fun v => Prolong (E v) fun v w => PLift (v = w)) w)
    (Q w) ℂ => A.submatrix (fun p : Prolong P E w =>
      ⟨p.1, p.2.1, (prolongRefl (E p.1) w).symm p.2.2⟩) id) h

theorem unitRightFlat_mulOpen (x : L.paths.intertwiners α.paths) :
    comp (unitRightFlat α).toIntertwiner (comp (mulOpen (one L) x) (unitOpen L)) = x :=
  Subtype.ext <| funext fun n => funext fun v =>
    (whisker_relabelFlat_mul (unit_right_val α) _).trans
      (amplify_refl_mul (P := K.Path n) (E := α.Edge) (x.1 n) v)

end Links5
