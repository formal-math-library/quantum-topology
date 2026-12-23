import Canon.Models.FoundationalLemmas.RelativeTensor.BarProducts

/-!
# The colimit of the simplicial type of chains

The legs of the cocone that composes a whole chain `v 0 ⟶ v 1 ⟶ ⋯ ⟶ v 1 ⟶ v 2` form a colimit
cocone as soon as composition of `v 0 ⟶ v 1` with `v 1 ⟶ v 2` is onto and identifies two pairs
only by the relation that moves an endomorphism of `v 1` from one factor to the other.

## Main definitions and results

* `FoundationalLemmas.Chain.chainCocone`: the cocone of the composites of whole chains.
* `FoundationalLemmas.Chain.nonempty_isColimit_chainCocone`: the criterion for a colimit.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

noncomputable section

namespace FoundationalLemmas

namespace Chain

/-- A segment conjugated by identities does not depend on the set of cells on which the chain
is given. -/
theorem eqToHom_seg_restrict {K : Type} [Category.{0} K] {m : ℕ} {v : Fin (m + 1) → K}
    (x : ∀ c : Fin m, True → (v c.castSucc ⟶ v c.succ)) {S : Fin m → Prop}
    {a b : Fin (m + 1)} (h h' : a ≤ b) (hS : Covers S a b) {k k' l l' : K}
    (e₁ : k = k') (q₁ : k' = v a) (q₂ : v b = l') (e₂ : l' = l) :
    eqToHom e₁ ≫ (eqToHom q₁ ≫ seg (S := S) (fun c _ => x c trivial) a b h hS ≫ eqToHom q₂) ≫
        eqToHom e₂ =
      eqToHom (e₁.trans q₁) ≫ seg (S := fun _ => True) x a b h' (fun _ _ _ => trivial) ≫
        eqToHom (q₂.trans e₂) := by
  subst e₁ q₁ q₂ e₂
  rw [seg_restrict (S := fun _ => True) x (fun _ _ => trivial)]
  simp

variable {K : Type} [Category.{0} K] (v : Fin 3 → K)

/-- The object `[a]` of the opposite of the simplex category. -/
abbrev barIndex (a : ℕ) : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of.{1} fun _ => ⦋a⦌)

/-- The cells of the value of the bar construction at `X`. -/
abbrev barLen (X : (DeltaN.{1} 1)ᵒᵖ) : ℕ := ((DeltaN.barOverObj X.unop).left.shape 0).len

/-- The morphism at a cell of a chain of the bar construction. -/
def link {X : (DeltaN.{1} 1)ᵒᵖ} (x : (barProd v).obj X) (c : Fin (barLen X)) :
    at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) c.castSucc ⟶
      at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) c.succ :=
  edges (I := DeltaN.two) (P := fun _ => True) (fun i _ => x i) c trivial

/-- A chain of the bar construction from its morphisms at the cells. -/
def ofLinks {X : (DeltaN.{1} 1)ᵒᵖ} (l : ∀ c : Fin (barLen X),
    at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) c.castSucc ⟶
      at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) c.succ) : (barProd v).obj X :=
  fun i => l (cell i)

variable {v}

/-- The morphisms at the cells of the chain with given morphisms. -/
theorem link_ofLinks {X : (DeltaN.{1} 1)ᵒᵖ} (l : ∀ c : Fin (barLen X),
    at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) c.castSucc ⟶
      at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) c.succ) (c : Fin (barLen X)) :
    link v (ofLinks v l) c = l c := by
  have key : ∀ (d : Fin (barLen X)) (_ : d = c)
      (e₁ : at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) c.castSucc =
        at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) d.castSucc)
      (e₂ : at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) d.succ =
        at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) c.succ),
      eqToHom e₁ ≫ l d ≫ eqToHom e₂ = l c := by
    rintro d rfl e₁ e₂
    simp
  exact key _ (cell_num (I := (DeltaN.barOverObj X.unop).left.shape) c) _ _

/-- A chain is determined by its morphisms at the cells. -/
theorem barProd_ext {X : (DeltaN.{1} 1)ᵒᵖ} {x y : (barProd v).obj X}
    (h : ∀ c, link v x c = link v y c) : x = y := funext fun i => by
  have hx := edges_cell (I := DeltaN.two) (X := DeltaN.barOverObj X.unop) (P := fun _ => True)
    (fun k _ => x k) i trivial
  have hy := edges_cell (I := DeltaN.two) (X := DeltaN.barOverObj X.unop) (P := fun _ => True)
    (fun k _ => y k) i trivial
  exact hx.symm.trans ((h (cell i)).trans hy)

/-- The image of a chain under a morphism of the bar construction: a cell gets the composite
of the cells that it covers. -/
theorem link_map {X Y : (DeltaN.{1} 1)ᵒᵖ} (f : X ⟶ Y) (x : (barProd v).obj X)
    (c : Fin (barLen Y)) (a b : Fin (barLen X + 1))
    (ha : DeltaN.barFun (f.unop 0).toOrderHom c.castSucc = a)
    (hb : DeltaN.barFun (f.unop 0).toOrderHom c.succ = b) (h : a ≤ b)
    (e₁ : at' (I := DeltaN.two) v (DeltaN.barOverObj Y.unop) c.castSucc =
      at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) a)
    (e₂ : at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop) b =
      at' (I := DeltaN.two) v (DeltaN.barOverObj Y.unop) c.succ) :
    link v ((barProd v).map f x) c =
      eqToHom e₁ ≫ seg (S := fun _ => True) (fun d _ => link v x d) a b h
        (fun _ _ _ => trivial) ≫ eqToHom e₂ := by
  subst ha hb
  have key : ∀ (d : Fin (barLen Y)) (_ : d = c)
      (k₁ : at' (I := DeltaN.two) v (DeltaN.barOverObj Y.unop) c.castSucc =
        at' (I := DeltaN.two) v (DeltaN.barOverObj Y.unop) d.castSucc)
      (k₂ : at' (I := DeltaN.two) v (DeltaN.barOverObj Y.unop) d.succ =
        at' (I := DeltaN.two) v (DeltaN.barOverObj Y.unop) c.succ)
      (S : Fin (barLen X) → Prop)
      (g₁ : DeltaN.barFun (f.unop 0).toOrderHom d.castSucc ≤
        DeltaN.barFun (f.unop 0).toOrderHom d.succ)
      (hS : Covers S (DeltaN.barFun (f.unop 0).toOrderHom d.castSucc)
        (DeltaN.barFun (f.unop 0).toOrderHom d.succ))
      (q₁ : at' (I := DeltaN.two) v (DeltaN.barOverObj Y.unop) d.castSucc =
        at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop)
          (DeltaN.barFun (f.unop 0).toOrderHom d.castSucc))
      (q₂ : at' (I := DeltaN.two) v (DeltaN.barOverObj X.unop)
          (DeltaN.barFun (f.unop 0).toOrderHom d.succ) =
        at' (I := DeltaN.two) v (DeltaN.barOverObj Y.unop) d.succ),
      eqToHom k₁ ≫ (eqToHom q₁ ≫ seg (S := S) (fun d _ => link v x d) _ _ g₁ hS ≫
          eqToHom q₂) ≫ eqToHom k₂ =
        eqToHom e₁ ≫ seg (S := fun _ => True) (fun d _ => link v x d) _ _ h
          (fun _ _ _ => trivial) ≫ eqToHom e₂ := by
    rintro d rfl k₁ k₂ S g₁ hS q₁ q₂
    exact eqToHom_seg_restrict (fun d _ => link v x d) g₁ _ hS k₁ q₁ q₂ k₂
  exact key _ (cell_num (I := (DeltaN.barOverObj Y.unop).left.shape) c) _ _ _ _ _ _ _

variable (v)

/-- The object over `[2]` of the ends `0` and `2`. -/
def endsOver : Over (DeltaN.of.{1} DeltaN.two) :=
  Over.mk (show DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two from
    fun _ => SimplexCategory.mkOfLe 0 2 (Fin.zero_le _))

/-- The morphism from the ends to a value of the bar construction. -/
def toEnds (X : (DeltaN.{1} 1)ᵒᵖ) :
    (op (DeltaN.barOverObj X.unop) : (Over (DeltaN.of.{1} DeltaN.two))ᵒᵖ) ⟶ op endsOver :=
  (Over.homMk (U := endsOver) (ActArrow.ends X.unop) (funext fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i
    · rfl
    · exact DeltaN.barCellFun_last _)).op

/-- The morphisms to the ends are compatible with the bar construction. -/
theorem toEnds_naturality {X Y : (DeltaN.{1} 1)ᵒᵖ} (f : X ⟶ Y) :
    (DeltaN.cellular.{1} DeltaN.two).ι.op.map (DeltaN.bar.{1}.op.map f) ≫ toEnds Y =
      toEnds X :=
  Quiver.Hom.unop_inj (Over.OverMorphism.ext (ActArrow.ends_comp f.unop))

/-- The composite of a whole chain of the bar construction. -/
def total {X : (DeltaN.{1} 1)ᵒᵖ} (x : (barProd v).obj X) : v 0 ⟶ v 2 :=
  eqToHom (by rfl) ≫ (famMap (I := DeltaN.two) v (toEnds X)).map
    (num (I := endsOver.left.shape) (0 : Fin 1)) (fun i _ => x i) ≫ eqToHom (by rfl)

variable {v}

/-- Equal morphisms of families have the same value on a tuple of all members. -/
theorem map_congr {A B : TypeProd} {g g' : A ⟶ B} (h : g = g') (j : Fin B.card)
    (x : ∀ i, A.mem i) : g.map j (fun i _ => x i) = g'.map j (fun i _ => x i) := by
  subst h
  rfl

/-- The composite of a whole chain is not changed by the bar construction. -/
theorem total_map {X Y : (DeltaN.{1} 1)ᵒᵖ} (f : X ⟶ Y) (x : (barProd v).obj X) :
    total v ((barProd v).map f x) = total v x := by
  have h := ((functor (I := DeltaN.two) v).map_comp _ (toEnds Y)).symm.trans
    (congrArg (functor (I := DeltaN.two) v).map (toEnds_naturality f))
  exact congrArg (fun φ => eqToHom _ ≫ φ ≫ eqToHom _) (map_congr h _ x)

variable (v)

/-- The cocone of the composites of whole chains. -/
def chainCocone : Cocone (barProd v) where
  pt := v 0 ⟶ v 2
  ι :=
    { app := fun _ => ↾fun x => total v x
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x => total_map f x }

/-- The first morphism of a chain of length two. -/
def first (x : (barProd v).obj (barIndex 0)) : v 0 ⟶ v 1 :=
  eqToHom (by rfl) ≫ link v x (0 : Fin 2) ≫ eqToHom (by rfl)

/-- The second morphism of a chain of length two. -/
def second (x : (barProd v).obj (barIndex 0)) : v 1 ⟶ v 2 :=
  eqToHom (by rfl) ≫ link v x (1 : Fin 2) ≫ eqToHom (by rfl)

/-- The chain of length two of two morphisms. -/
def pair (a : v 0 ⟶ v 1) (b : v 1 ⟶ v 2) : (barProd v).obj (barIndex 0) :=
  ofLinks v (X := barIndex 0) (fun c : Fin 2 => Fin.cases a (Fin.cases b fun i => i.elim0) c)

/-- The chain of length three of three morphisms. -/
def triple (a : v 0 ⟶ v 1) (g : v 1 ⟶ v 1) (b : v 1 ⟶ v 2) : (barProd v).obj (barIndex 1) :=
  ofLinks v (X := barIndex 1)
    (fun c : Fin 3 => Fin.cases a (Fin.cases g (Fin.cases b fun i => i.elim0)) c)

/-- The map to `[0]` of a vertex `l` of `[1]`. -/
def vertexMap (l : Fin 2) : barIndex 1 ⟶ barIndex 0 :=
  (show DeltaN.of.{1} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of.{1} (fun _ : Fin 1 => ⦋1⦌) from
    fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op

variable {v}

/-- A chain of length two is the pair of its morphisms. -/
theorem pair_first_second (x : (barProd v).obj (barIndex 0)) :
    pair v (first v x) (second v x) = x := by
  refine barProd_ext fun c => (link_ofLinks _ c).trans ?_
  induction c using Fin.cases with
  | zero =>
    exact (Category.id_comp _).trans (Category.comp_id _)
  | succ c =>
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
    exact (Category.id_comp _).trans (Category.comp_id _)

/-- The composite of a pair. -/
theorem total_pair (a : v 0 ⟶ v 1) (b : v 1 ⟶ v 2) : total v (pair v a b) = a ≫ b := by
  have h := seg_succ (S := fun _ : Fin 2 => True) (v := fun i => at' (I := DeltaN.two) v
      (DeltaN.barOverObj (barIndex 0).unop) i)
    (fun d _ => link v (pair v a b) d) (a := 0) (1 : Fin 2) (Fin.zero_le _) (Fin.zero_le _)
    (fun _ _ _ => trivial)
  have h1 : seg (S := fun _ : Fin 2 => True) (fun d _ => link v (pair v a b) d)
      (0 : Fin 3) (2 : Fin 3) (Fin.zero_le _) (fun _ _ _ => trivial) = a ≫ b := by
    refine h.trans ?_
    refine congrArg₂ (· ≫ ·) ?_ (link_ofLinks _ _)
    exact (seg_single (fun d (_ : (fun _ : Fin 2 => True) d) => link v (pair v a b) d)
      (0 : Fin 2) (Fin.zero_le _) (fun _ _ _ => trivial)).trans (link_ofLinks _ _)
  refine Eq.trans ?_ h1
  unfold total
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  change eqToHom _ ≫ seg _ _ _ _ _ ≫ eqToHom _ = _
  have key : ∀ (S : Fin 2 → Prop) (lo hi : Fin 3) (_ : lo = 0) (_ : hi = 2) (g : lo ≤ hi)
      (hS : Covers S lo hi)
      (e₁ : v 0 = at' (I := DeltaN.two) v (DeltaN.barOverObj (barIndex 0).unop) lo)
      (e₂ : at' (I := DeltaN.two) v (DeltaN.barOverObj (barIndex 0).unop) hi = v 2),
      eqToHom e₁ ≫ seg (S := S) (fun d _ => link v (pair v a b) d) lo hi g hS ≫ eqToHom e₂ =
        seg (S := fun _ : Fin 2 => True) (fun d _ => link v (pair v a b) d)
          (0 : Fin 3) (2 : Fin 3) (Fin.zero_le _) (fun _ _ _ => trivial) := by
    rintro S lo hi rfl rfl g hS e₁ e₂
    rw [seg_restrict (S := fun _ : Fin 2 => True) (fun d _ => link v (pair v a b) d)
      (fun _ _ => trivial)]
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact key _ _ _ rfl rfl _ _ _ _

/-- The vertex `0` of `[1]` multiplies the middle morphism into the second factor. -/
theorem map_vertexMap_zero (a : v 0 ⟶ v 1) (g : v 1 ⟶ v 1) (b : v 1 ⟶ v 2) :
    (barProd v).map (vertexMap 0) (triple v a g b) = pair v a (g ≫ b) := by
  refine barProd_ext fun c => Eq.trans ?_ (link_ofLinks _ c).symm
  induction c using Fin.cases with
  | zero =>
    refine (link_map (vertexMap 0) (triple v a g b) (0 : Fin 2) (0 : Fin 3).castSucc
      (0 : Fin 3).succ rfl rfl (Fin.zero_le _) rfl rfl).trans ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).trans
      ((seg_single _ _ _ _).trans (link_ofLinks _ _))
  | succ c =>
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
    refine (link_map (vertexMap 0) (triple v a g b) (1 : Fin 2) (1 : Fin 3).castSucc
      (2 : Fin 3).succ rfl rfl (by decide) rfl rfl).trans ?_
    refine ((Category.id_comp _).trans (Category.comp_id _)).trans ?_
    refine (seg_succ _ (2 : Fin 3) (by decide) (by decide) (fun _ _ _ => trivial)).trans ?_
    exact congrArg₂ (· ≫ ·) ((seg_single _ (1 : Fin 3) (by decide)
      (fun _ _ _ => trivial)).trans (link_ofLinks _ _)) (link_ofLinks _ _)

/-- The vertex `1` of `[1]` multiplies the middle morphism into the first factor. -/
theorem map_vertexMap_one (a : v 0 ⟶ v 1) (g : v 1 ⟶ v 1) (b : v 1 ⟶ v 2) :
    (barProd v).map (vertexMap 1) (triple v a g b) = pair v (a ≫ g) b := by
  refine barProd_ext fun c => Eq.trans ?_ (link_ofLinks _ c).symm
  induction c using Fin.cases with
  | zero =>
    refine (link_map (vertexMap 1) (triple v a g b) (0 : Fin 2) (0 : Fin 3).castSucc
      (1 : Fin 3).succ rfl rfl (Fin.zero_le _) rfl rfl).trans ?_
    refine ((Category.id_comp _).trans (Category.comp_id _)).trans ?_
    refine (seg_succ _ (1 : Fin 3) (by decide) (by decide) (fun _ _ _ => trivial)).trans ?_
    exact congrArg₂ (· ≫ ·) ((seg_single _ (0 : Fin 3) (by decide)
      (fun _ _ _ => trivial)).trans (link_ofLinks _ _)) (link_ofLinks _ _)
  | succ c =>
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
    refine (link_map (vertexMap 1) (triple v a g b) (1 : Fin 2) (2 : Fin 3).castSucc
      (2 : Fin 3).succ rfl rfl (by decide) rfl rfl).trans ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).trans
      ((seg_single _ _ _ _).trans (link_ofLinks _ _))

/-- **The colimit of the chains.**  If every morphism `v 0 ⟶ v 2` is a composite through `v 1`,
and two factorisations differ by moving endomorphisms of `v 1` from one factor to the other,
the composites of whole chains are a colimit cocone. -/
theorem nonempty_isColimit_chainCocone
    (hsurj : ∀ q : v 0 ⟶ v 2, ∃ (a : v 0 ⟶ v 1) (b : v 1 ⟶ v 2), a ≫ b = q)
    (hrel : ∀ (a a' : v 0 ⟶ v 1) (b b' : v 1 ⟶ v 2), a ≫ b = a' ≫ b' →
      Relation.EqvGen (fun s s' : (v 0 ⟶ v 1) × (v 1 ⟶ v 2) =>
        ∃ g : v 1 ⟶ v 1, s.1 ≫ g = s'.1 ∧ g ≫ s'.2 = s.2) (a, b) (a', b')) :
    Nonempty (IsColimit (chainCocone v)) := by
  choose fst' snd' hq using hsurj
  have hbal : ∀ (s : Cocone (barProd v)) (a a' : v 0 ⟶ v 1) (b b' : v 1 ⟶ v 2),
      a ≫ b = a' ≫ b' → s.ι.app (barIndex 0) (pair v a b) =
        s.ι.app (barIndex 0) (pair v a' b') := by
    intro s a a' b b' h
    have key : ∀ p p' : (v 0 ⟶ v 1) × (v 1 ⟶ v 2),
        Relation.EqvGen (fun s s' : (v 0 ⟶ v 1) × (v 1 ⟶ v 2) =>
          ∃ g : v 1 ⟶ v 1, s.1 ≫ g = s'.1 ∧ g ≫ s'.2 = s.2) p p' →
        s.ι.app (barIndex 0) (pair v p.1 p.2) = s.ι.app (barIndex 0) (pair v p'.1 p'.2) := by
      intro p p' hp
      induction hp with
      | rel p p' h =>
        obtain ⟨g, h₁, h₂⟩ := h
        have h0 := ConcreteCategory.congr_hom (s.w (vertexMap 0)) (triple v p.1 g p'.2)
        have h1 := ConcreteCategory.congr_hom (s.w (vertexMap 1)) (triple v p.1 g p'.2)
        change s.ι.app (barIndex 0) ((barProd v).map (vertexMap 0) _) = _ at h0
        change s.ι.app (barIndex 0) ((barProd v).map (vertexMap 1) _) = _ at h1
        rw [map_vertexMap_zero, h₂] at h0
        rw [map_vertexMap_one, h₁] at h1
        exact h0.trans h1.symm
      | refl p => rfl
      | symm p p' _ ih => exact ih.symm
      | trans p p' p'' _ _ ih ih' => exact ih.trans ih'
    exact key _ _ (hrel a a' b b' h)
  refine ⟨{
    desc := fun s => ↾fun q => s.ι.app (barIndex 0) (pair v (fst' q) (snd' q))
    fac := fun s X => ConcreteCategory.hom_ext _ _ fun x => ?_
    uniq := fun s m hm => ConcreteCategory.hom_ext _ _ fun q => ?_ }⟩
  · let f : X ⟶ barIndex 0 := (show DeltaN.of.{1} (fun _ : Fin 1 => ⦋0⦌) ⟶ X.unop from
      fun k => SimplexCategory.const ⦋0⦌ (X.unop.shape k) 0).op
    change s.ι.app (barIndex 0) (pair v (fst' (total v x)) (snd' (total v x))) = s.ι.app X x
    have hx := ConcreteCategory.congr_hom (s.w f) x
    change s.ι.app (barIndex 0) ((barProd v).map f x) = _ at hx
    refine Eq.trans ?_ hx
    conv_rhs => rw [← pair_first_second ((barProd v).map f x)]
    refine hbal s _ _ _ _ ?_
    rw [hq, ← total_pair, pair_first_second, total_map]
  · have h := ConcreteCategory.congr_hom (hm (barIndex 0)) (pair v (fst' q) (snd' q))
    exact (congrArg (fun r => m r) ((total_pair _ _).trans (hq q))).symm.trans h

end Chain

end FoundationalLemmas
