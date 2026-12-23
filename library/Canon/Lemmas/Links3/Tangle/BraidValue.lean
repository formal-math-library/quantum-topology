/-
The value of the diagram of a braid and the action of the braid on a tensor power.
-/
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Links3.Tangle.ClosureValue
import Canon.Published3.Tangle.BraidClosure
import Canon.ReshetikhinTuraev.Invariant

/-!
# Values of braid diagrams

A braid diagram with strands that run upwards is coloured by objects `F i` with morphisms to one
object `X` of a braided category.  The tensor product of these morphisms intertwines the value of
the diagram and the action of the braid on the tensor power of `X`.

## Main results

* `Published3.BraidValue.wordEvaluation_braidTangles`: the value of a braid diagram.
* `Published3.BraidValue.evaluation_closedBraidDiagram`: the value of the closure of a braid.
-/

universe u v w w'

namespace Published3.BraidValue

open CategoryTheory MonoidalCategory Diagram.Layered SlicedTangle ClosureValue BraidRep

variable {I : Type w} {K : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] (F : I → C) {X : C} (j : ∀ i, F i ⟶ X)

/-- The end of a strand that runs upwards. -/
def up (i : I) : TangleEnd I := (i, true)

/-- The tensor product of the given morphisms, from the object of a row to a tensor power of `X`. -/
def rowMap : (c : List I) → (endsObject F (c.map up) ⟶ tensorPow X c.length)
  | [] => 𝟙 (𝟙_ C)
  | i :: c => j i ⊗ₘ rowMap c

variable [BraidedCategory C]

/-- The braiding, or its inverse, of the two factors of a tensor power after those of `p`. -/
def crossAt (X : C) (o : Bool) (a b : I) (q : List I) :
    (p : List I) → (tensorPow X (p ++ a :: b :: q).length ⟶ tensorPow X (p ++ b :: a :: q).length)
  | [] => if o then (braidFirst X (tensorPow X q.length)).hom
      else (braidFirst X (tensorPow X q.length)).inv
  | _ :: p => X ◁ crossAt X o a b q p

variable {bot top : K → List (TangleEnd I)} (θ : 𝟭 C ≅ 𝟭 C)
  (G : ∀ k, endsObject F (bot k) ⟶ endsObject F (top k))

omit [BraidedCategory C] in
/-- A morphism between two strands with further strands on the right. -/
theorem endsWhisker_pair (a b c d : I) (q : List (TangleEnd I)) (g : F a ⊗ F b ⟶ F c ⊗ F d) :
    endsWhisker F [] q (s := [up a, up b]) (t := [up c, up d])
        ((endsObjectPair F (up a) (up b)).hom ≫ g ≫ (endsObjectPair F (up c) (up d)).inv) =
      (α_ (F a) (F b) (endsObject F q)).inv ≫ g ▷ endsObject F q ≫
        (α_ (F c) (F d) (endsObject F q)).hom := by
  rw [endsWhisker_nil_left]
  dsimp [endsObjectAppend, endsObjectPair, endsObject, TangleEnd.toObject,
    RibbonDiagramB.signedObj, up]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

/-- One crossing of a braid. -/
theorem cross_rowMap (o : Bool) (a b : I) (p q : List I)
    (h : (p ++ a :: b :: q).map up = p.map up ++ [up a, up b] ++ q.map up)
    (h' : p.map up ++ [up b, up a] ++ q.map up = (p ++ b :: a :: q).map up) :
    cast F h ≫ endsWhisker F (p.map up) (q.map up)
      (ElementaryTangle.evaluation θ F G (.cross (up a) (up b) o)) ≫ cast F h' ≫
        rowMap F j (p ++ b :: a :: q) =
      rowMap F j (p ++ a :: b :: q) ≫ crossAt X o a b q p := by
  induction p with
  | nil =>
    refine (Category.id_comp _).trans ?_
    refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
    have hf {A B Q A' B' Q' : C} (f : A ⟶ A') (g : B ⟶ B') (r : Q ⟶ Q') (u : A ⊗ B ⟶ B ⊗ A)
        (u' : A' ⊗ B' ⟶ B' ⊗ A') (hu : (f ⊗ₘ g) ≫ u' = u ≫ (g ⊗ₘ f)) :
        ((α_ A B Q).inv ≫ u ▷ Q ≫ (α_ B A Q).hom) ≫ (g ⊗ₘ f ⊗ₘ r) =
          (f ⊗ₘ g ⊗ₘ r) ≫ (α_ A' B' Q').inv ≫ u' ▷ Q' ≫ (α_ B' A' Q').hom := by
      have h : u ▷ Q ≫ ((g ⊗ₘ f) ⊗ₘ r) = ((f ⊗ₘ g) ⊗ₘ r) ≫ u' ▷ Q' := by
        rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id, hu]
      rw [Category.assoc, Category.assoc, ← associator_naturality, reassoc_of% h,
        associator_inv_naturality_assoc]
    cases o
    · refine (congrArg (· ≫ _) (endsWhisker_pair F a b b a _ (β_ (F b) (F a)).inv)).trans ?_
      refine (hf (j a) (j b) (rowMap F j q) _ (β_ X X).inv ?_).trans (congrArg (_ ≫ ·) ?_)
      · rw [Iso.comp_inv_eq, Category.assoc, BraidedCategory.braiding_naturality,
          Iso.inv_hom_id_assoc]
      · exact (Category.assoc _ _ _).symm
    · exact (congrArg (· ≫ _) (endsWhisker_pair F a b b a _ (β_ (F a) (F b)).hom)).trans
        (hf (j a) (j b) (rowMap F j q) _ (β_ X X).hom (BraidedCategory.braiding_naturality _ _))
  | cons x p ih =>
    have h₀ : (p ++ a :: b :: q).map up = p.map up ++ [up a, up b] ++ q.map up :=
      List.tail_eq_of_cons_eq h
    have h₁ : p.map up ++ [up b, up a] ++ q.map up = (p ++ b :: a :: q).map up :=
      List.tail_eq_of_cons_eq h'
    have e₀ : cast F h = F x ◁ cast F h₀ := cast_cons F (up x) h₀
    have e₁ : cast F h' = F x ◁ cast F h₁ := cast_cons F (up x) h₁
    have e₂ := endsWhisker_cons F (up x) (p.map up) (q.map up)
      (ElementaryTangle.evaluation θ F G (.cross (up a) (up b) o))
    have comb {V V' A A' B B' : C} (c : A ⟶ A') (w : A' ⟶ B') (c' : B' ⟶ B) (f : V ⟶ V')
        {D D' : C} (r : B ⟶ D) (s : A ⟶ D') (k : D' ⟶ D) (hk : c ≫ w ≫ c' ≫ r = s ≫ k) :
        V ◁ c ≫ V ◁ w ≫ V ◁ c' ≫ (f ⊗ₘ r) = (f ⊗ₘ s) ≫ V' ◁ k := by
      rw [← id_tensorHom, ← id_tensorHom, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hk]
      simp
    exact (congrArg₂ (fun u v => u ≫ v) e₀ (congrArg₂ (fun u v => u ≫ v) e₂
      (congrArg (fun u => u ≫ _) e₁))).trans (comb _ _ _ (j x) _ _ _ (ih h₀ h₁))

/-- The identity between two tensor powers. -/
def powCast (X : C) {m n : ℕ} (h : m = n) : tensorPow X m ⟶ tensorPow X n :=
  eqToHom (congrArg (tensorPow X) h)

omit [RightRigidCategory C] [BraidedCategory C] in
theorem powCast_succ (X : C) {m n : ℕ} (h : m = n) (h' : m + 1 = n + 1) :
    (powCast X h' : X ⊗ tensorPow X m ⟶ X ⊗ tensorPow X n) = X ◁ powCast X h := by
  subst h
  exact (whiskerLeft_id _ _).symm

omit [RightRigidCategory C] in
/-- The action of one letter on a tensor power. -/
theorem rep_letter (X : C) {m : ℕ} (k : Fin m) (o : Bool) :
    (rep X (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk [(k, o)]))).hom =
      if o then (gen X m k).hom else (gen X m k).inv := by
  cases o with
  | true =>
    have h : (FreeGroup.mk [(k, true)] : FreeGroup (Fin (m + 1 - 1))) = FreeGroup.of k := rfl
    rw [h, Braid.BraidGroup.mk_of, rep_σ X m k, if_pos rfl]
  | false =>
    have h : (FreeGroup.mk [(k, false)] : FreeGroup (Fin (m + 1 - 1))) = (FreeGroup.of k)⁻¹ := rfl
    rw [h, map_inv, map_inv, Braid.BraidGroup.mk_of, rep_σ X m k]
    exact (if_neg (by decide)).symm

omit [RightRigidCategory C] in
/-- The braiding of the factors after those of the row `p` is the action of a letter. -/
theorem crossAt_comp_powCast (X : C) (o : Bool) (a b : I) (q p : List I) {n : ℕ}
    (h : (p ++ a :: b :: q).length = n + 1) (h' : (p ++ b :: a :: q).length = n + 1) (k : Fin n)
    (hk : k.val = p.length) :
    crossAt X o a b q p ≫ powCast X h' = powCast X h ≫
      if o then (gen X n k).hom else (gen X n k).inv := by
  induction p generalizing n with
  | nil =>
    obtain rfl : q.length + 1 = n := Nat.succ.inj h
    obtain rfl : k = 0 := Fin.ext hk
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | cons x p ih =>
    have h₀ : (p ++ a :: b :: q).length = n := Nat.succ.inj h
    have h₁ : (p ++ b :: a :: q).length = n := Nat.succ.inj h'
    obtain _ | m := n
    · exact k.elim0
    obtain ⟨k', rfl⟩ : ∃ k' : Fin m, k = k'.succ :=
      ⟨⟨p.length, by have := k.2; simp at hk; omega⟩, Fin.ext (by simpa using hk)⟩
    have comb {A B A' B' : C} {c : A ⟶ B} {r : B ⟶ B'} {r' : A ⟶ A'} {g : A' ⟶ B'}
        (h : c ≫ r = r' ≫ g) : X ◁ c ≫ X ◁ r = X ◁ r' ≫ X ◁ g := by
      rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp]
    have e := comb (ih h₀ h₁ k' (by simpa using hk))
    have e₀ := powCast_succ X h₀ h
    have e₁ := powCast_succ X h₁ h'
    refine (congrArg (_ ≫ ·) e₁).trans (e.trans ((congrArg (· ≫ _) e₀.symm).trans ?_))
    cases o <;> rfl

section Word

variable {n : ℕ}

omit [BraidedCategory C] in
theorem map_up_ofFn (N : Fin n → I) : List.ofFn (fun a => up (N a)) = (List.ofFn N).map up := by
  rw [List.map_ofFn]
  rfl

/-- The tensor product of the given morphisms, for a row of `n` strands. -/
def powMap (N : Fin n → I) : endsObject F (List.ofFn fun a => up (N a)) ⟶ tensorPow X n :=
  cast F (map_up_ofFn N) ≫ rowMap F j (List.ofFn N) ≫ powCast X List.length_ofFn

omit [BraidedCategory C] in
theorem powMap_eq (N : Fin n → I) (c : List I) (hc : List.ofFn N = c)
    (h : List.ofFn (fun a => up (N a)) = c.map up) (h' : c.length = n) :
    powMap F j N = cast F h ≫ rowMap F j c ≫ powCast X h' := by
  subst hc
  rfl

/-- One letter of a braid word. -/
theorem letter_powMap (N M : Fin n → I) (k : Fin (n - 1)) (o : Bool) {a b : I} {p q : List I}
    {P Q : List (TangleEnd I)} (hP : P = p.map up) (hQ : Q = q.map up)
    (hN : List.ofFn N = p ++ a :: b :: q) (hM : List.ofFn M = p ++ b :: a :: q)
    (hk : k.val = p.length)
    (h : List.ofFn (fun x => up (N x)) = P ++ [up a, up b] ++ Q)
    (h' : P ++ [up b, up a] ++ Q = List.ofFn fun x => up (M x)) :
    cast F h ≫ endsWhisker F P Q (ElementaryTangle.evaluation θ F G (.cross (up a) (up b) o)) ≫
        cast F h' ≫ powMap F j M =
      powMap F j N ≫ (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk [(k, o)]))).hom := by
  subst hP hQ
  obtain _ | n := n
  · exact k.elim0
  have h₁ : (p ++ a :: b :: q).map up = p.map up ++ [up a, up b] ++ q.map up := by simp
  have h₂ : p.map up ++ [up b, up a] ++ q.map up = (p ++ b :: a :: q).map up := by simp
  have hl : (p ++ a :: b :: q).length = n + 1 := by rw [← hN, List.length_ofFn]
  have hl' : (p ++ b :: a :: q).length = n + 1 := by rw [← hM, List.length_ofFn]
  have e := cross_rowMap F j θ G o a b p q h₁ h₂
  have e' := crossAt_comp_powCast X o a b q p hl hl' k hk
  have h₃ : List.ofFn (fun x => up (N x)) = (p ++ a :: b :: q).map up := by rw [map_up_ofFn, hN]
  have h₄ : List.ofFn (fun x => up (M x)) = (p ++ b :: a :: q).map up := by rw [map_up_ofFn, hM]
  rw [powMap_eq F j N _ hN h₃ hl, powMap_eq F j M _ hM h₄ hl']
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (rep_letter X k o)).symm
  have comb {A A₁ A₂ A₃ A₄ A₅ B D D' : C} {c : A ⟶ A₁} {w : A₁ ⟶ A₂} {c' : A₂ ⟶ A₃}
      {c'' : A₃ ⟶ A₄} {r : A₄ ⟶ D} {l : D ⟶ D'} {x : A ⟶ A₅} {x' : A₅ ⟶ A₁} {y : A₂ ⟶ A₄}
      {r' : A₅ ⟶ B} {g : B ⟶ D} {l' : B ⟶ D'} {g' : D' ⟶ D'} (hc : c = x ≫ x') (hy : c' ≫ c'' = y)
      (he : x' ≫ w ≫ y ≫ r = r' ≫ g) (he' : g ≫ l = l' ≫ g') :
      c ≫ w ≫ c' ≫ c'' ≫ r ≫ l = (x ≫ r' ≫ l') ≫ g' := by
    rw [hc, reassoc_of% hy, Category.assoc, reassoc_of% he, he']
    simp
  exact comb (cast_comp_cast F h₃ h₁).symm (cast_comp_cast F h' h₄) e e'

/-- **The value of a braid diagram.**  The letters of the word are stacked from the bottom to the
top, and in a product of braids the right factor acts first, so that the word is reversed. -/
theorem wordEvaluation_braidTangles (w : List (Fin (n - 1) × Bool)) (N M : Fin n → I)
    (hM : M = N ∘ Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    (h : IsPath TangleEnd.flip bot top (List.ofFn fun x => up (N x))
      (braidTangles w fun x => up (N x)) (List.ofFn fun x => up (M x))) :
    wordEvaluation θ F G (braidTangles w fun x => up (N x)) h ≫ powMap F j M =
      powMap F j N ≫ (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse))).hom := by
  induction w generalizing N with
  | nil =>
    have h₁ : (FreeGroup.mk [] : FreeGroup (Fin (n - 1))) = 1 := rfl
    obtain rfl : M = N := hM.trans (by rw [h₁, map_one, map_one]; rfl)
    rw [List.reverse_nil, h₁, map_one, map_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | cons l w ih =>
    obtain ⟨k, o⟩ := l
    set N' : Fin n → I := N ∘ Braid.BraidGroup.adjSwap n k
    have hM' : M = N' ∘ Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
      rw [hM, Braid.BraidGroup.toPerm_mk_cons]
      rfl
    have hN := (ofFn_eq_take_append N k).trans (List.append_assoc _ _ _)
    have hN' : List.ofFn N' = _ := (ofFn_comp_adjSwap N k).trans (List.append_assoc _ _ _)
    have hP : (List.ofFn fun x => up (N x)).take k = ((List.ofFn N).take k).map up := by
      rw [map_up_ofFn, List.map_take]
    have hQ : (List.ofFn fun x => up (N x)).drop (k + 2) = ((List.ofFn N).drop (k + 2)).map up := by
      rw [map_up_ofFn, List.map_drop]
    have hk : k.val = ((List.ofFn N).take k).length := by
      have := k.2
      simp only [List.length_take, List.length_ofFn]
      omega
    have hs : (List.ofFn fun x => up (N x)).take k ++
        [up (N ⟨k + 1, by omega⟩), up (N ⟨k, by omega⟩)] ++
          (List.ofFn fun x => up (N x)).drop (k + 2) = List.ofFn fun x => up (N' x) :=
      (ofFn_comp_adjSwap (fun x => up (N x)) k).symm
    have h₂ : IsPath TangleEnd.flip bot top (List.ofFn fun x => up (N' x))
        (braidTangles w fun x => up (N' x)) (List.ofFn fun x => up (M x)) := hs ▸ h.2
    have e := letter_powMap F j θ G N N' k o hP hQ hN hN' hk h.1 hs
    have e₁ := wordEvaluation_cast F θ G hs.symm rfl h₂ h.2
    have e₂ : (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk ((k, o) :: w).reverse))).hom =
        (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk [(k, o)]))).hom ≫
          (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse))).hom := by
      have h₃ : (FreeGroup.mk ((k, o) :: w).reverse : FreeGroup (Fin (n - 1))) =
          FreeGroup.mk w.reverse * FreeGroup.mk [(k, o)] := by
        rw [List.reverse_cons]
        rfl
      rw [h₃, map_mul, map_mul]
      rfl
    have comb {A A₁ A₂ A₃ A₄ D D' : C} {c : A ⟶ A₁} {u : A₁ ⟶ A₂} {v : A₂ ⟶ A₄} {c' : A₂ ⟶ A₃}
        {v' : A₃ ⟶ A₄} {m : A₄ ⟶ D} {m' : A₃ ⟶ D'} {m'' : A ⟶ D'} {g : D' ⟶ D'} {r : D' ⟶ D}
        (hv : v = c' ≫ v' ≫ 𝟙 A₄) (hi : v' ≫ m = m' ≫ r) (he : c ≫ u ≫ c' ≫ m' = m'' ≫ g) :
        (c ≫ u ≫ v) ≫ m = m'' ≫ g ≫ r := by
      rw [hv, Category.comp_id, Category.assoc, Category.assoc, Category.assoc, hi]
      simpa using congrArg (· ≫ r) he
    exact (comb e₁ (ih N' hM' h₂) e).trans (congrArg (_ ≫ ·) e₂.symm)

/-- The tensor product of morphisms from `X`, for a row. -/
def rowProj (r : ∀ i, X ⟶ F i) : (c : List I) → (tensorPow X c.length ⟶ endsObject F (c.map up))
  | [] => 𝟙 (𝟙_ C)
  | i :: c => r i ⊗ₘ rowProj r c

/-- The tensor product of morphisms from `X`, for a row of `n` strands. -/
def powProj (r : ∀ i, X ⟶ F i) (N : Fin n → I) :
    tensorPow X n ⟶ endsObject F (List.ofFn fun a => up (N a)) :=
  powCast X List.length_ofFn.symm ≫ rowProj F r (List.ofFn N) ≫ cast F (map_up_ofFn N).symm

omit [BraidedCategory C] in
theorem rowMap_comp_rowProj (r : ∀ i, X ⟶ F i) (h : ∀ i, j i ≫ r i = 𝟙 (F i)) (c : List I) :
    rowMap F j c ≫ rowProj F r c = 𝟙 _ := by
  induction c with
  | nil => exact Category.id_comp _
  | cons i c ih =>
    exact (tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ (fun u v => u ⊗ₘ v) (h i) ih).trans (id_tensorHom_id _ _))

omit [BraidedCategory C] in
theorem rowProj_comp_rowMap (r : ∀ i, X ⟶ F i) (c : List I) (f : Fin c.length → (X ⟶ X))
    (hf : ∀ a, f a = r (c.get a) ≫ j (c.get a)) :
    rowProj F r c ≫ rowMap F j c =
      ReshetikhinTuraev.braidClosureValue.tensorPowMap c.length f := by
  induction c with
  | nil => exact Category.id_comp _
  | cons i c ih =>
    exact (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (fun u v => u ⊗ₘ v) (hf 0).symm
      (ih (fun a => f a.succ) fun a => hf a.succ))

omit [BraidedCategory C] in
theorem powMap_comp_powProj (r : ∀ i, X ⟶ F i) (h : ∀ i, j i ≫ r i = 𝟙 (F i)) (N : Fin n → I) :
    powMap F j N ≫ powProj F r N = 𝟙 _ := by
  have comb {A B D D' : C} (c : A ≅ B) (p : D ≅ D') {f : B ⟶ D} {g : D ⟶ B} (hf : f ≫ g = 𝟙 B) :
      (c.hom ≫ f ≫ p.hom) ≫ p.inv ≫ g ≫ c.inv = 𝟙 A := by
    simp [reassoc_of% hf]
  exact comb (eqToIso (congrArg (endsObject F) (map_up_ofFn N)))
    (eqToIso (congrArg (tensorPow X) List.length_ofFn)) (rowMap_comp_rowProj F j r h (List.ofFn N))

omit [BraidedCategory C] in
theorem powProj_comp_powMap (r : ∀ i, X ⟶ F i) (N : Fin n → I) :
    powProj F r N ≫ powMap F j N =
      ReshetikhinTuraev.braidClosureValue.tensorPowMap n fun a => r (N a) ≫ j (N a) := by
  have comb {A B D D' : C} (c : A ≅ B) (p : D ≅ D') {f : B ⟶ D} {g : D ⟶ B} {k : D ⟶ D}
      (hf : g ≫ f = k) : (p.inv ≫ g ≫ c.inv) ≫ c.hom ≫ f ≫ p.hom = p.inv ≫ k ≫ p.hom := by
    simp [reassoc_of% hf]
  have hc {m : ℕ} (h : m = n) (f : Fin n → (X ⟶ X)) :
      (eqToIso (congrArg (tensorPow X) h)).inv ≫
        ReshetikhinTuraev.braidClosureValue.tensorPowMap m (fun a => f (a.cast h)) ≫
          (eqToIso (congrArg (tensorPow X) h)).hom =
      ReshetikhinTuraev.braidClosureValue.tensorPowMap n f := by
    subst h
    exact (Category.id_comp _).trans (Category.comp_id _)
  refine (comb (eqToIso (congrArg (endsObject F) (map_up_ofFn N)))
    (eqToIso (congrArg (tensorPow X) List.length_ofFn)) (rowProj_comp_rowMap F j r (List.ofFn N)
      (fun a => r (N (a.cast List.length_ofFn)) ≫ j (N (a.cast List.length_ofFn))) ?_)).trans
    (hc List.length_ofFn fun a => r (N a) ≫ j (N a))
  exact fun a => congrArg (fun i => r i ≫ j i) (List.get_ofFn N a).symm

/-- **The value of the closure of a braid**, coloured by objects `F i` that are direct summands of
`X`: the trace of the action of the braid on the tensor power of `X`, cut down to the summands. -/
theorem evaluation_closedBraidDiagram (hθ : TensorCat.IsTwist θ) (r : ∀ i, X ⟶ F i)
    (h : ∀ i, j i ≫ r i = 𝟙 (F i)) (w : List (Fin (n - 1) × Bool)) (N : Fin n → I)
    (hN : braidEnds (Braid.BraidGroup.mk n (FreeGroup.mk w)) (fun x => (N x, true)) =
      fun x => (N x, true)) :
    (closedBraidDiagram bot top w (fun x => (N x, true)) hN).evaluation θ F G =
      TensorCat.ribbonTrace θ
        ((ReshetikhinTuraev.braidClosureValue.tensorPowMap n fun a => r (N a) ≫ j (N a)) ≫
          (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse))).hom) := by
  have hM : N = N ∘ Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) :=
    funext fun a => (congrArg Prod.fst (congrFun hN a)).symm
  let T : SlicedTangle bot top (List.ofFn fun x => up (N x)) (List.ofFn fun x => up (N x)) :=
    (braidDiagram bot top w fun x => up (N x)).copy rfl (congrArg List.ofFn hN)
  have e : T.evaluation θ F G ≫ powMap F j N =
      powMap F j N ≫ (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse))).hom :=
    wordEvaluation_braidTangles F j θ G w N N hM T.2
  refine (evaluation_rightClosure F θ G hθ (fun a ha => ?_) T).trans ?_
  · obtain ⟨x, rfl⟩ := (List.mem_ofFn' _ _).1 ha
    rfl
  · rw [← powProj_comp_powMap F j r N, Category.assoc, ← e, TensorCat.ribbonTrace_comm,
      Category.assoc, powMap_comp_powProj F j r h N, Category.comp_id]

end Word

end Published3.BraidValue
