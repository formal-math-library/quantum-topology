import Canon.Lemmas.RepresentationTheory.CellAction.Edge
import Canon.Lemmas.RepresentationTheory.CellAction.Cells

/-!
# Vertices and ideals over a forest of letters

When the letters with non-zero pairings form a forest with at most one multiple edge in each
component, the vertices are a base, either a letter of a simply-laced component or a level of a
multiple edge, followed by a path along simple edges. The ideal of a vertex is that of its base,
pulled along the path.
-/

open MvPolynomial

namespace CellAction

variable {k S : Type} [Field k]

/-- The bases of vertices: a letter, or a level of an edge with its top letter and its partner. -/
inductive Base (S : Type) : Type
  | root (r : S)
  | level (s o : S) (n : ℕ)

namespace Base

/-- The top letter of a base. -/
def top : Base S → S
  | root r => r
  | level s _ _ => s

/-- The letters of a base. -/
def letters : Base S → List S
  | root r => [r]
  | level s o _ => [s, o]

/-- The degree of the top of the ring of a base. -/
def height : Base S → ℕ
  | root _ => 1
  | level _ _ n => n

/-- The letter at the end of a path from a base, listed backwards. -/
def last (β : Base S) : List S → S
  | [] => β.top
  | c :: _ => c

theorem top_mem_letters (β : Base S) : β.top ∈ β.letters := by
  cases β <;> simp [top, letters]

theorem last_mem (β : Base S) (l : List S) : β.last l ∈ l ++ β.letters := by
  cases l <;> simp [last, top_mem_letters]

end Base

namespace Weights

variable (Ω : Weights k S)

/-- A simple edge. -/
def IsSimple (a b : S) : Prop := a ≠ b ∧ Ω.entry a b = -1 ∧ Ω.entry b a = -1

/-- A multiple edge. -/
def IsMultiple (a b : S) : Prop := Ω.IsEdge a b ∧ ¬Ω.IsSimple a b

/-- The letters with non-zero pairings form a forest with at most one multiple edge in each
component, and `len` is the length of the braid relation of a multiple edge. -/
structure IsForest (len : S → S → ℕ) : Prop where
  symm : ∀ {a b}, Ω.entry a b = 0 → Ω.entry b a = 0
  noCycle : ∀ {a b : S} {l : List S}, (a :: l ++ [b]).Nodup → l ≠ [] →
    (a :: l ++ [b]).IsChain (fun x y => Ω.entry x y ≠ 0) → Ω.entry a b = 0
  oneMultiple : ∀ {a b : S} {l : List S} (hl : l ≠ []), (a :: l ++ [b]).Nodup →
    (a :: l ++ [b]).IsChain (fun x y => Ω.entry x y ≠ 0) →
    Ω.IsMultiple a (l.head hl) → Ω.IsMultiple (l.getLast hl) b → False
  three_le : ∀ {a b}, Ω.IsMultiple a b → 3 ≤ len a b
  len_comm : ∀ {a b}, Ω.IsMultiple a b → len b a = len a b
  pairSeq_ne_zero : ∀ {a b}, Ω.IsMultiple a b → ∀ n, 1 ≤ n → n < len a b →
    (pairSeq (Ω.edgeConst a b) n).2 ≠ 0
  pairSeq_len : ∀ {a b}, Ω.IsMultiple a b → (pairSeq (Ω.edgeConst a b) (len a b)).2 = 0

/-- A path along simple edges away from a base, listed backwards. -/
def IsPathFrom (β : Base S) : List S → Prop
  | [] => True
  | c :: l => Ω.IsSimple c (β.last l) ∧ c ∉ l ++ β.letters ∧ IsPathFrom β l

/-- A base: a letter from which no path along simple edges meets a multiple edge, or a level of a
multiple edge. -/
def IsBase (len : S → S → ℕ) : Base S → Prop
  | .root r => ∀ l, Ω.IsPathFrom (.root r) l → ∀ t, ¬Ω.IsMultiple ((Base.root r).last l) t
  | .level s o n => Ω.IsMultiple s o ∧ 1 ≤ n ∧ n < len s o

variable {Ω}

theorem IsSimple.symm {a b : S} (h : Ω.IsSimple a b) : Ω.IsSimple b a := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem IsSimple.entry_ne {a b : S} (h : Ω.IsSimple a b) : Ω.entry a b ≠ 0 := by
  rw [h.2.1]; exact neg_ne_zero.2 one_ne_zero

theorem IsMultiple.symm {a b : S} (h : Ω.IsMultiple a b) : Ω.IsMultiple b a :=
  ⟨h.1.symm, fun h' => h.2 h'.symm⟩

theorem IsPathFrom.of_append {β : Base S} : ∀ {A l : List S}, Ω.IsPathFrom β (A ++ l) →
    Ω.IsPathFrom β l
  | [], _, h => h
  | _ :: _, _, h => of_append h.2.2

theorem IsPathFrom.nodup {β : Base S} : ∀ {l : List S}, Ω.IsPathFrom β l → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => List.nodup_cons.2 ⟨fun hm => h.2.1 (List.mem_append_left _ hm), h.2.2.nodup⟩

end Weights

/-- A vertex: a base and a path from it. -/
@[ext]
structure Vertex (Ω : Weights k S) (len : S → S → ℕ) : Type where
  base : Base S
  path : List S
  isBase : Ω.IsBase len base
  isPath : Ω.IsPathFrom base path

namespace Vertex

variable {Ω : Weights k S} {len : S → S → ℕ}

/-- The letter of a vertex. -/
def letter (v : Vertex Ω len) : S := v.base.last v.path

/-- The letters of the support of a vertex. -/
def supp (v : Vertex Ω len) : List S := v.path ++ v.base.letters

theorem letter_mem_supp (v : Vertex Ω len) : v.letter ∈ v.supp := v.base.last_mem v.path

end Vertex

namespace Weights

variable [NeZero (2 : k)] [Fintype S] [DecidableEq S] (Ω : Weights k S)

/-- The ideal of a base. -/
noncomputable def baseIdeal : Base S → Ideal (MvPolynomial S k)
  | .root r => Ideal.span (insert (X r ^ 2) (X '' {a | a ≠ r}))
  | .level s o n => Ω.levelIdeal s o n

/-- The ideal of the end of a path. -/
noncomputable def pathIdeal (β : Base S) : List S → Ideal (MvPolynomial S k)
  | [] => Ω.baseIdeal β
  | c :: l => Ω.pull c (pathIdeal β l)

end Weights

namespace Vertex

variable [NeZero (2 : k)] [Fintype S] [DecidableEq S] {Ω : Weights k S} {len : S → S → ℕ}

/-- The ideal of a vertex. -/
noncomputable def ideal (v : Vertex Ω len) : Ideal (MvPolynomial S k) :=
  Ω.pathIdeal v.base v.path

end Vertex

namespace Weights

variable [NeZero (2 : k)] [Fintype S] [DecidableEq S] {Ω : Weights k S} {len : S → S → ℕ}
  {β : Base S}

theorem X_mem_pathIdeal {a : S} : ∀ {l : List S}, a ∉ l ++ β.letters →
    (X a : MvPolynomial S k) ∈ Ω.pathIdeal β l
  | [], ha => by
    cases β with
    | root r => exact Ideal.subset_span (Set.mem_insert_of_mem _
        ⟨a, fun e => ha (by simp [e, Base.letters]), rfl⟩)
    | level s o n =>
      exact Ω.edgeIdeal_le_levelIdeal n (Ω.X_mem_edgeIdeal
        (fun e => ha (by simp [e, Base.letters])) fun e => ha (by simp [e, Base.letters]))
  | c :: l, ha => Ω.X_mem_pull (fun e => ha (by simp [e]))
      (X_mem_pathIdeal fun hm => ha (List.mem_cons_of_mem _ hm))

theorem demazure_mem_pathIdeal (hβ : Ω.IsBase len β) : ∀ (l : List S),
    ∀ f ∈ Ω.pathIdeal β l, Ω.demazure (β.last l) f ∈ Ω.pathIdeal β l
  | [] => by
    cases β with
    | root r =>
      refine Ω.demazure_mem_span fun g hg => ?_
      rcases hg with rfl | ⟨a, ha, rfl⟩
      · change Ω.demazure r (X r ^ 2) ∈ _
        rw [pow_two, demazure_mul, demazure_X_self, refl_X_self,
          show (1 : MvPolynomial S k) * X r + (X r - Ω.root r) * 1 = Ω.nbrSum r by
            rw [Ω.root_eq]; ring, nbrSum]
        refine neg_mem (sum_mem fun a ha => Ideal.mul_mem_left _ _ ?_)
        exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨a, Finset.ne_of_mem_erase ha, rfl⟩)
      · change Ω.demazure r (X a) ∈ _
        rw [Ω.demazure_X_of_ne ha]; exact zero_mem _
    | level s o n => exact Ω.demazure_mem_levelIdeal hβ.1.1.ne n
  | _ :: _ => fun _ hf => Ω.demazure_mem_pull hf

theorem constCoeff_pathIdeal (hβ : Ω.IsBase len β) : ∀ (l : List S),
    ∀ f ∈ Ω.pathIdeal β l, constCoeff k f = 0
  | [] => fun f hf => by
    cases β with
    | root r =>
      induction hf using Submodule.span_induction with
      | mem g hg => rcases hg with rfl | ⟨a, -, rfl⟩ <;> simp [constCoeff_pow]
      | zero => simp
      | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
      | smul r p _ hp => rw [smul_eq_mul, constCoeff_mul, hp, mul_zero]
    | level s o n => exact Ω.constCoeff_levelIdeal hβ.1.1 hβ.2.1 hf
  | _ :: _ => fun _ hf => Ω.constCoeff_pull (constCoeff_pathIdeal hβ _) hf

theorem linCoeff_pathIdeal (hβ : Ω.IsBase len β) (l : List S) {f : MvPolynomial S k}
    (hf : f ∈ Ω.pathIdeal β l) : linCoeff k (β.last l) f = 0 := by
  rw [← Ω.constCoeff_demazure]
  exact constCoeff_pathIdeal hβ l _ (demazure_mem_pathIdeal hβ l f hf)

theorem hasTop_pathIdeal (hfor : Ω.IsForest len) (hβ : Ω.IsBase len β) : ∀ {l : List S},
    Ω.IsPathFrom β l → HasTop (Ω.pathIdeal β l) (β.height + l.length)
  | [], _ => by
    cases β with
    | root r =>
      refine hasTop_one (fun a b => ?_) ⟨X r, isHomogeneous_X k r, fun h => ?_⟩
      · by_cases ha : a = r
        · subst ha
          by_cases hb : b = a
          · subst hb; rw [← pow_two]; exact Ideal.subset_span (Set.mem_insert _ _)
          · exact Ideal.mul_mem_left _ _ (X_mem_pathIdeal (l := []) (by simp [Base.letters, hb]))
        · exact Ideal.mul_mem_right _ _ (X_mem_pathIdeal (l := []) (by simp [Base.letters, ha]))
      · have := linCoeff_pathIdeal hβ [] h
        simp [Base.last, Base.top, linCoeff_X] at this
    | level s o n =>
      exact Ω.hasTop_levelIdeal hβ.1.1 hβ.2.1 (hfor.pairSeq_ne_zero hβ.1 n hβ.2.1 hβ.2.2)
  | c :: l, h => by
    rw [List.length_cons, ← add_assoc]
    exact Ω.hasTop_pull (hasTop_pathIdeal hfor hβ h.2.2) (X_mem_pathIdeal h.2.1)

end Weights

namespace Vertex

variable [NeZero (2 : k)] [Fintype S] [DecidableEq S] {Ω : Weights k S} {len : S → S → ℕ}

variable (Ω len) in
/-- The cells of a forest. -/
noncomputable def cells : Cells Ω (Vertex Ω len) where
  π := letter
  depth v := ((v.base.height + v.path.length : ℕ) : ℤ)
  ideal := ideal
  demazure_mem v := Weights.demazure_mem_pathIdeal v.isBase v.path
  constCoeff_ideal v := Weights.constCoeff_pathIdeal v.isBase v.path
  linCoeff_ideal v _ := Weights.linCoeff_pathIdeal v.isBase v.path

theorem X_mem_ideal (v : Vertex Ω len) {a : S} (ha : a ∉ v.supp) :
    (X a : MvPolynomial S k) ∈ v.ideal :=
  Weights.X_mem_pathIdeal ha

theorem hasTop (hfor : Ω.IsForest len) (v : Vertex Ω len) :
    HasTop v.ideal (v.base.height + v.path.length) :=
  Weights.hasTop_pathIdeal hfor v.isBase v.isPath

end Vertex

end CellAction
