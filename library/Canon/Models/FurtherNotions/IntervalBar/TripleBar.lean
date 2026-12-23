import Canon.FactorizationHomology.IntervalAlgebra.AssocRL.Witnesses.Triples
import Canon.Models.FurtherNotions.IntervalBar.ActionBar
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.BarConstruction
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveColimitUnique
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp

/-!
# The two-sided bar construction of a monoid with a set at each side

In the sets with the cartesian product, an algebra over `AssocRL` is a monoid `A` with a pointed
right `A`-set `P` and a pointed left `A`-set `Q`.  The products of the members of the families
`(P, A, …, A, Q)` form the simplicial set `B(P, A, Q)`.

## Main results

* `ComparisonTheorems.IntervalModules.toActionBar`: the maps from these families to their products.
* `ComparisonTheorems.IntervalModules.isBarConstruction_triple`: `B(P, A, Q)` is the two-sided bar
  construction.
* `ComparisonTheorems.IntervalModules.exists_isColimitCocone_actionBar_iff`: its colimit is the balanced
  product.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial InfinityCat
  ComparisonTheorems.IntervalAlgebra ComparisonTheorems.IntervalAlgebra.AssocRL
  ComparisonTheorems.IntervalAlgebra.AssocRL.Triples InfinityCat.MonoidBar

noncomputable section

namespace ComparisonTheorems.IntervalModules

/-- A transformation that tensors the families `(M, A, …, A, N)`, on the simplex category with
lifted objects, gives a two-sided bar construction. -/
theorem isBarConstruction_of_simplexMap {V : SSet.{u}} {q : V ⟶ NFin.{u}} {E : assocRL.{u}.1 ⟶ V}
    {S : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ (underlying q : SSet.{u})}
    (hq : InfinityCat.IsSymmetricMonoidal q) (hE : IsOperadMap assocRL.2 q E)
    (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ V) (h₀ : SSet.ι₀ ≫ G = simplexMap ≫ barFamilies ≫ E)
    (h₁ : SSet.ι₁ ≫ G = simplexMap ≫ S ≫ (underlying q).ι)
    (h : ∀ X : (DeltaN.{u} 1)ᵒᵖ,
      let e := SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm X)) (𝟙 Δ[1]) ≫ G)
      IsCoCartesianEdge q e ∧ ∃ n, q.app _ e = (NFin.fold n).edge) :
    IsBarConstruction q E S := by
  refine ⟨hq, hE, inv simplexMap ▷ Δ[1] ≫ G, ?_, ?_, fun I => ?_⟩
  · rw [SSet.ι₀_comp_assoc, h₀, IsIso.inv_hom_id_assoc]
  · rw [SSet.ι₁_comp_assoc, h₁, IsIso.inv_hom_id_assoc]
  · rw [HoCat.component_whiskerRight]
    obtain ⟨X, hX⟩ := nerveEquiv.symm.surjective ((inv simplexMap).app _ I)
    rw [← hX]
    exact h X

/-! ### Colours and fibres -/

section Fibres

variable {a b : ℕ}

/-- The first member of each family lies in the right module. -/
theorem barColour_zero : barColour (0 : Fin (a + 2)) = .L :=
  if_pos rfl

/-- The inner members of each family lie in the algebra. -/
theorem barColour_mid (i : Fin a) : barColour i.castSucc.succ = .M := by
  simp [barColour, Fin.ext_iff, i.is_lt.ne]

/-- The last member of each family lies in the left module. -/
theorem barColour_last : barColour (Fin.last (a + 1)) = .R := by
  simp [barColour, Fin.ext_iff]

/-- The members of an interval of places, in increasing order. -/
theorem map_val_eq_range' {l : List (Fin (a + 2))} (hl : l.Pairwise (· < ·)) {s t : ℕ}
    (h : ∀ i, i ∈ l ↔ s < i ∧ (i : ℕ) ≤ t) (ht : t ≤ a + 1) :
    l.map Fin.val = List.range' (s + 1) (t - s) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_map.2 hl)
    List.pairwise_lt_range' fun n => ?_
  simp only [List.mem_map, h, List.mem_range'_1]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro hn
    exact ⟨⟨n, by omega⟩, by simp only; omega, rfl⟩

/-- An initial interval of places, without its first member. -/
theorem exists_eq_cons {l : List (Fin (a + 2))} (hl : l.Pairwise (· < ·)) {t : ℕ}
    (h : ∀ i, i ∈ l ↔ (i : ℕ) ≤ t) : ∃ l' : List (Fin (a + 2)), l = 0 :: l' ∧
      l'.Pairwise (· < ·) ∧ ∀ i, i ∈ l' ↔ 0 < (i : ℕ) ∧ (i : ℕ) ≤ t := by
  have h₀ : (0 : Fin (a + 2)) ∈ l := (h 0).2 (Nat.zero_le t)
  rcases l with _ | ⟨i, l'⟩
  · simp at h₀
  obtain ⟨hi, hl'⟩ := List.pairwise_cons.1 hl
  obtain rfl : 0 = i := (List.mem_cons.1 h₀).elim id fun h => absurd (hi _ h) (Fin.not_lt_zero i)
  refine ⟨l', rfl, hl', fun i => ⟨fun hi' => ⟨hi i hi', (h i).1 (List.mem_cons_of_mem _ hi')⟩,
    fun ⟨h₁, h₂⟩ => (List.mem_cons.1 ((h i).2 h₂)).resolve_left ?_⟩⟩
  rintro rfl
  exact h₁.false

/-- A final interval of places, without its last member. -/
theorem exists_eq_concat {l : List (Fin (a + 2))} (hl : l.Pairwise (· < ·)) {t : ℕ} (ht : t ≤ a)
    (h : ∀ i, i ∈ l ↔ t < (i : ℕ)) : ∃ l' : List (Fin (a + 2)), l = l' ++ [Fin.last _] ∧
      l'.Pairwise (· < ·) ∧ ∀ i, i ∈ l' ↔ t < (i : ℕ) ∧ (i : ℕ) ≤ a := by
  have h₀ : Fin.last (a + 1) ∈ l := (h _).2 (Nat.lt_succ_of_le ht)
  rcases l.eq_nil_or_concat' with rfl | ⟨l', i, rfl⟩
  · simp at h₀
  obtain ⟨hl', -, hi⟩ := List.pairwise_append.1 hl
  replace hi := fun j hj => hi j hj i (List.mem_singleton_self i)
  obtain rfl : Fin.last _ = i := (List.mem_append.1 h₀).elim
    (fun h => absurd (hi _ h) (Fin.le_last i).not_gt) List.mem_singleton.1
  refine ⟨l', rfl, hl', fun i => ⟨fun hi' => ⟨(h i).1 (List.mem_append_left _ hi'),
    Nat.lt_succ_iff.1 (Fin.lt_def.1 (hi i hi'))⟩,
    fun ⟨h₁, h₂⟩ => (List.mem_append.1 ((h i).2 h₁)).resolve_right fun h => ?_⟩⟩
  obtain rfl := List.mem_singleton.1 h
  simp at h₂

variable (φ : Fin (b + 1) →o Fin (a + 1))

/-- The factors of the first product. -/
theorem mem_fibre_zero (i : Fin (a + 2)) :
    i ∈ sortedFibre (SimplexCategory.II.map' φ) 0 ↔ (i : ℕ) ≤ φ 0 := by
  rw [mem_sortedFibre, ← Fin.castSucc_zero, SimplexCategory.II.map'_eq_castSucc_iff]
  simp [Fin.le_def]

/-- The factors of the last product. -/
theorem mem_fibre_last (i : Fin (a + 2)) :
    i ∈ sortedFibre (SimplexCategory.II.map' φ) (Fin.last _) ↔ (φ (Fin.last b) : ℕ) < i := by
  rw [mem_sortedFibre, SimplexCategory.II.map'_eq_last_iff]
  exact ⟨fun h => h _, fun h j =>
    Fin.lt_def.2 ((Fin.le_def.1 (φ.monotone (Fin.le_last j))).trans_lt h)⟩

/-- The factors of an inner product. -/
theorem mem_fibre_mid (j : Fin b) (i : Fin (a + 2)) :
    i ∈ sortedFibre (SimplexCategory.II.map' φ) j.castSucc.succ ↔
      (φ j.castSucc : ℕ) < i ∧ (i : ℕ) ≤ φ j.succ := by
  rw [mem_sortedFibre, Fin.succ_castSucc, SimplexCategory.II.map'_eq_castSucc_iff, and_comm]
  refine and_congr ⟨fun h => h _ Fin.castSucc_lt_succ, fun h k hk => ?_⟩ Iff.rfl
  exact Fin.lt_def.2 ((Fin.le_def.1 (φ.monotone (Fin.le_castSucc_iff.2 hk))).trans_lt h)

end Fibres

/-! ### The products of the members -/

section Members

variable {A P Q : Type} [Monoid A] [MulAction Aᵐᵒᵖ P] [MulAction A Q] {a b : ℕ}

/-- The members of a family `(p, g₁, …, gₐ, q)`, with their colours. -/
def members (x : ∀ i : Fin (a + 2), Value A P Q (barColour i)) (i : Fin (a + 2)) :
    Element A P Q :=
  ⟨barColour i, x i⟩

omit [MulAction Aᵐᵒᵖ P] [MulAction A Q] in
/-- A product of neighbours in the middle. -/
theorem prod_members (x : ∀ i : Fin (a + 2), Value A P Q (barColour i)) {l : List (Fin (a + 2))}
    (hl : l.Pairwise (· < ·)) {s t : ℕ} (h : ∀ i, i ∈ l ↔ s < i ∧ (i : ℕ) ≤ t) (ht : t ≤ a) :
    ((l.map (members x)).map toMonoid).prod =
      segProd (fun i => toMonoid (members x i.castSucc.succ)) s t := by
  let F : ℕ → A := fun n => if h : n < a then toMonoid (members x (Fin.castSucc ⟨n, h⟩).succ) else 1
  have e : (l.map (members x)).map toMonoid = (l.map Fin.val).map fun n => F (n - 1) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨h₁, h₂⟩ := (h i).1 hi
    have hi' : (i : ℕ) - 1 < a := by omega
    refine Eq.symm ((dif_pos hi').trans (congrArg (fun j => toMonoid (members x j)) ?_))
    exact Fin.ext (show (i : ℕ) - 1 + 1 = i by omega)
  rw [e, map_val_eq_range' hl h (by omega), segProd]
  refine congrArg List.prod ?_
  rw [List.range'_succ_left, List.map_map]
  rfl

variable (p₀ : P) (q₀ : Q)

/-- The members of a family `(p, g₁, …, gₐ, q)`, as elements of `P`, `A` and `Q`. -/
def coords (x : ∀ i : Fin (a + 2), Value A P Q (barColour i)) : P × (Fin a → A) × Q :=
  (mulRight p₀ (members x 0), fun i => toMonoid (members x i.castSucc.succ),
    mulLeft (members x (Fin.last _)) q₀)

omit [MulAction A Q] in
/-- The elements of colour `L` are those of `P`. -/
theorem bijective_mulRight {c : Colour} (h : c = .L) :
    Function.Bijective fun x : Value A P Q c => mulRight p₀ ⟨c, x⟩ := by
  subst h
  exact Function.bijective_id

omit [MulAction Aᵐᵒᵖ P] [MulAction A Q] in
/-- The elements of colour `M` are those of the monoid. -/
theorem bijective_toMonoid {c : Colour} (h : c = .M) :
    Function.Bijective fun x : Value A P Q c => toMonoid ⟨c, x⟩ := by
  subst h
  exact Function.bijective_id

omit [MulAction Aᵐᵒᵖ P] in
/-- The elements of colour `R` are those of `Q`. -/
theorem bijective_mulLeft {c : Colour} (h : c = .R) :
    Function.Bijective fun x : Value A P Q c => mulLeft ⟨c, x⟩ q₀ := by
  subst h
  exact Function.bijective_id

/-- A family is determined by its members, and all members occur. -/
theorem bijective_coords : Function.Bijective (coords (A := A) (a := a) p₀ q₀) := by
  constructor
  · intro x y h
    refine funext fun i => ?_
    induction i using Fin.cases with
    | zero => exact (bijective_mulRight p₀ barColour_zero).1 (congrArg Prod.fst h)
    | succ i =>
      induction i using Fin.lastCases with
      | last => exact (bijective_mulLeft q₀ barColour_last).1 (congrArg (fun z => z.2.2) h)
      | cast i =>
        exact (bijective_toMonoid (barColour_mid i)).1 (congrFun (congrArg (fun z => z.2.1) h) i)
  · rintro ⟨p, g, q⟩
    obtain ⟨x₀, h₀⟩ := (bijective_mulRight (A := A) (Q := Q) p₀ (barColour_zero (a := a))).2 p
    obtain ⟨x₁, h₁⟩ := (bijective_mulLeft (A := A) (P := P) q₀ (barColour_last (a := a))).2 q
    choose y hy using fun i => (bijective_toMonoid (A := A) (P := P) (Q := Q)
      (barColour_mid (a := a) i)).2 (g i)
    let r : ∀ i : Fin (a + 1), Value A P Q (barColour i.succ) :=
      Fin.lastCases (motive := fun i => Value A P Q (barColour i.succ)) x₁ y
    refine ⟨Fin.cases (motive := fun i => Value A P Q (barColour i)) x₀ r, Prod.ext h₀
      (Prod.ext (funext fun i => ?_) ?_)⟩
    · refine (congrArg (fun z => toMonoid (A := A) (P := P) (Q := Q) ⟨_, z⟩) ?_).trans (hy i)
      exact Fin.lastCases_castSucc (motive := fun i => Value A P Q (barColour i.succ)) ..
    · refine (congrArg (fun z => mulLeft (A := A) (P := P) (Q := Q) ⟨_, z⟩ q₀) ?_).trans h₁
      exact Fin.lastCases_last (motive := fun i => Value A P Q (barColour i.succ)) ..

/-- A product of colour `L`, as an element of `P`. -/
theorem mulRight_product {c : Colour} (h : c = .L) (l : List (Element A P Q)) :
    mulRight p₀ ⟨c, product p₀ q₀ l c⟩ = l.foldl mulRight p₀ := by
  subst h
  rfl

/-- A product of colour `M`, as an element of the monoid. -/
theorem toMonoid_product {c : Colour} (h : c = .M) (l : List (Element A P Q)) :
    toMonoid ⟨c, product p₀ q₀ l c⟩ = (l.map toMonoid).prod := by
  subst h
  rfl

/-- A product of colour `R`, as an element of `Q`. -/
theorem mulLeft_product {c : Colour} (h : c = .R) (l : List (Element A P Q)) :
    mulLeft ⟨c, product p₀ q₀ l c⟩ q₀ = l.foldr mulLeft q₀ := by
  subst h
  rfl

/-- The coordinates of the products of neighbours. -/
theorem coords_product (φ : Fin (b + 1) →o Fin (a + 1))
    (x : ∀ i : Fin (a + 2), Value A P Q (barColour i)) :
    coords p₀ q₀ (fun j => product p₀ q₀
        ((sortedFibre (SimplexCategory.II.map' φ) j).map (members x)) (barColour j)) =
      (MulOpposite.op (segProd (coords p₀ q₀ x).2.1 0 (φ 0)) • (coords p₀ q₀ x).1,
        barMap φ (coords p₀ q₀ x).2.1,
        segProd (coords p₀ q₀ x).2.1 (φ (Fin.last _)) a • (coords p₀ q₀ x).2.2) := by
  have hM {l : List (Fin (a + 2))} {s t : ℕ} (h : ∀ i, i ∈ l ↔ s < i ∧ (i : ℕ) ≤ t) (ht : t ≤ a) :
      ∀ y ∈ l.map (members x), y.1 = .M := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h₁, h₂⟩ := (h i).1 hi
    obtain ⟨j, rfl⟩ : ∃ j : Fin a, i = j.castSucc.succ :=
      ⟨⟨i - 1, by omega⟩, Fin.ext (show (i : ℕ) = i - 1 + 1 by omega)⟩
    exact barColour_mid j
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
  · refine (mulRight_product p₀ q₀ (barColour_zero (a := b)) _).trans ?_
    obtain ⟨l, e, hl, h⟩ := exists_eq_cons (pairwise_sortedFibre _ _) (mem_fibre_zero φ)
    have ht := Nat.lt_succ_iff.1 (φ 0).is_lt
    rw [e, List.map_cons, List.foldl_cons, foldl_mulRight (hM h ht), prod_members x hl h ht]
    rfl
  · refine (toMonoid_product p₀ q₀ (barColour_mid j) _).trans ?_
    exact prod_members x (pairwise_sortedFibre _ _) (mem_fibre_mid φ j)
      (Nat.lt_succ_iff.1 (φ j.succ).is_lt)
  · refine (mulLeft_product p₀ q₀ barColour_last _).trans ?_
    obtain ⟨l, e, hl, h⟩ := exists_eq_concat (pairwise_sortedFibre _ _)
      (Nat.lt_succ_iff.1 (φ (Fin.last b)).is_lt) (mem_fibre_last φ)
    rw [e, List.map_append, List.foldr_append, foldr_mulLeft (hM h le_rfl),
      prod_members x hl h le_rfl]
    rfl

/-- The maps from the families `(P, A, …, A, Q)` to the products of their members. -/
def toActionBar : (toSmallSimplex.{1} ⋙ barFunctor) ⋙ Triples.functor (A := A) p₀ q₀ ⟶
    (toSimplex ⋙ actionBar A P Q) ⋙ TypeProd.single where
  app X := ⟨fun _ => some (0 : Fin 1), fun j x => coords p₀ q₀ fun i =>
    x i (congrArg some (Subsingleton.elim (α := Fin 1) (0 : Fin 1) j))⟩
  naturality X Y f := TypeProd.hom_ext rfl fun j x => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine Eq.trans ?_ (coords_product p₀ q₀ (f.unop 0).toOrderHom fun i => x i rfl)
    refine congrArg (coords p₀ q₀) (funext fun k => ?_)
    refine congrArg (fun l => product (A := A) p₀ q₀ l (barColour k))
      (List.map_congr_left fun i hi => ?_)
    exact extend_of_eq (A := A) (α := Operators.Hom.map (barFunctor.map (toSmallSimplex.map f)))
      p₀ q₀ _ (congrArg some (mem_sortedFibre.1 hi))

/-- **The two-sided bar construction** of the right `A`-set `P` and the left `A`-set `Q` is
`B(P, A, Q)`. -/
theorem isBarConstruction_triple :
    IsBarConstruction TypeProd.proj (nerveMap (Triples.functor (A := A) p₀ q₀))
      (inv simplexMap ≫ nerveMap (toSimplex ⋙ actionBar A P Q) ≫ TypeProd.underlyingIso.hom) := by
  refine isBarConstruction_of_simplexMap TypeProd.isSymmetricMonoidal_proj
    (isOperadMap_functor p₀ q₀) (nerveHomotopy (toActionBar p₀ q₀))
    (ι₀_nerveHomotopy (toActionBar p₀ q₀)) ?_ fun X => ?_
  · rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact ι₁_nerveHomotopy (toActionBar p₀ q₀)
  · have e := component_nerveHomotopy (toActionBar (A := A) p₀ q₀) X
    refine ⟨(congrArg (IsCoCartesianEdge TypeProd.proj) e).mpr
      (TypeProd.isCoCartesianEdge_of_bijective _ fun j => ?_), (X.unop.shape 0).len + 2,
      (congrArg (TypeProd.proj.app (op ⦋1⦌)) e).trans (nerveMap_app_mk₁ TypeProd.index _)⟩
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (bijective_coords p₀ q₀).comp ⟨fun x y h => funext fun i => funext fun _ => congrFun h i,
      fun x => ⟨fun i _ => x i, rfl⟩⟩

end Members

/-! ### The balanced product -/

section Colimit

open Limits FoundationalLemmas

variable (A P Q : Type) [Monoid A] [MulAction Aᵐᵒᵖ P] [MulAction A Q]

/-- The balanced product is the colimit of `B(P, A, Q)`. -/
theorem exists_isColimit_actionBar :
    ∃ k : Cocone (toSimplex ⋙ actionBar A P Q), k.pt = Balanced A P Q ∧ Nonempty (IsColimit k) := by
  let _ := collageCategory A P Q
  obtain ⟨e⟩ := nonempty_barProd_iso A P Q
  obtain ⟨hk⟩ := Chain.nonempty_isColimit_chainCocone (v := ends)
    (fun q : Balanced A P Q => by
      induction q using Quot.ind with
      | mk s => exact ⟨s.1, s.2, rfl⟩)
    (fun (a a' : P) (b b' : Q) (h : Balanced.mk A P Q a b = Balanced.mk A P Q a' b') =>
      (balanced_eq_iff A P Q (a, b) (a', b')).1 h)
  exact ⟨(Cocone.precompose e.inv).obj (Chain.chainCocone ends), rfl,
    ⟨(IsColimit.precomposeInvEquiv e _).symm hk⟩⟩

/-- The sets that are colimits of `B(P, A, Q)` in the ∞-category of sets. -/
theorem exists_isColimitCocone_actionBar_iff (X : Type) :
    (∃ h : nerve (AsSmall.{1} SimplexCategoryᵒᵖ) ⊗ Δ[1] ⟶ (underlying TypeProd.proj : SSet.{1}),
      SSet.ι₀ ≫ h = inv simplexMap ≫ nerveMap (toSimplex ⋙ actionBar A P Q) ≫
        TypeProd.underlyingIso.hom ∧
      IsColimitCocone h (TypeProd.underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm X))) ↔
        Nonempty (X ≃ Balanced A P Q) := by
  obtain ⟨k, hkX, hk⟩ := exists_isColimit_actionBar A P Q
  have hk := (isColimitCocone_nerveCocone_iff k).2 hk
  constructor
  · rintro ⟨h, h₀, hh⟩
    have h₁ := (hh.iso_comp (asIso simplexMap)).comp_iso TypeProd.underlyingIso.symm
    have hX : TypeProd.underlyingIso.inv.app (op ⦋0⦌)
        (TypeProd.underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm X)) = nerveEquiv.symm X :=
      TypeProd.underlyingIso_inv_app_eq _ _ rfl
    rw [Iso.symm_hom, hX] at h₁
    have h₂ : SSet.ι₀ ≫ ((asIso simplexMap).hom ▷ Δ[1] ≫ h) ≫ TypeProd.underlyingIso.inv =
        nerveMap (toSimplex ⋙ actionBar A P Q) := by
      rw [Category.assoc, SSet.ι₀_comp_assoc, asIso_hom, reassoc_of% h₀, IsIso.hom_inv_id_assoc]
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) TypeProd.underlyingIso.hom_inv_id).trans (Category.comp_id _))
    obtain ⟨e⟩ := h₁.nonempty_iso_of_nerve hk ((ι₀_nerveCocone k).trans h₂.symm)
    exact ⟨(e ≪≫ eqToIso hkX).toEquiv⟩
  · rintro ⟨e⟩
    obtain ⟨h, h₀, hh⟩ := hk.exists_of_iso_nerve (eqToIso hkX ≪≫ e.symm.toIso)
    refine ⟨inv simplexMap ▷ Δ[1] ≫ h ≫ TypeProd.underlyingIso.hom, ?_,
      (hh.comp_iso TypeProd.underlyingIso).iso_comp (asIso simplexMap).symm⟩
    refine (SSet.ι₀_comp_assoc _ _).trans (congrArg (inv simplexMap ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ TypeProd.underlyingIso.hom) (h₀.trans (ι₀_nerveCocone k)))

end Colimit

end ComparisonTheorems.IntervalModules
