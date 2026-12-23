/-
Gluings of two 3-manifolds along torus ends.
-/
import Canon.Lemmas.Links3.Proofs.Manifold3.TorusEndedManifold
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Gluing
import Canon.Published3.Manifold3.TorusSplitting

/-!
# Gluings along tori

A gluing of the proofs exhibits a 3-manifold as the union of two manifolds with torus ends which
overlap in some of their ends.  It is an official splitting along tori with two pieces, such that
every torus has its first side on the first piece and its second side on the second piece.

## Main results

* `Published3.Links.TorusGluings.equiv`: the gluings of the proofs are these splittings.
-/

noncomputable section

namespace Published3.Links.TorusGluings

open SeibergWitten.TorsionSide TorusEndedManifold Function Set
open scoped Manifold ContDiff

/-- The two factors of a gluing. -/
abbrev factor (E₁ E₂ : TorusManifold) : Bool → TorusManifold
  | false => E₁
  | true => E₂

variable {E₁ E₂ M : TorusManifold}

/-! ### From gluings to splittings -/

section Gluing

variable (f : TorusGluing E₁ E₂ M)

/-- The ends of the two factors: the glued ones and those of the manifold. -/
def sideMap : (Fin f.numSeams × Bool) ⊕ Fin M.numEnds → Σ b, Fin (factor E₁ E₂ b).numEnds
  | .inl (k, false) => ⟨false, f.slot₁ k⟩
  | .inl (k, true) => ⟨true, f.slot₂ k⟩
  | .inr j => (f.endEquiv.symm j).elim (fun i => ⟨false, i.1⟩) fun i => ⟨true, i.1⟩

theorem sideMap_endEquiv (x : {i // i ∉ range f.slot₁} ⊕ {i // i ∉ range f.slot₂}) :
    sideMap f (.inr (f.endEquiv x)) = x.elim (fun i => ⟨false, i.1⟩) fun i => ⟨true, i.1⟩ := by
  rw [sideMap, Equiv.symm_apply_apply]

theorem sideMap_bijective : Bijective (sideMap f) := by
  constructor
  · have h1 (k : Fin f.numSeams) (c : Bool)
        (x : {i // i ∉ range f.slot₁} ⊕ {i // i ∉ range f.slot₂}) :
        sideMap f (.inl (k, c)) ≠ sideMap f (.inr (f.endEquiv x)) := by
      rw [sideMap_endEquiv]
      intro h
      rcases c with _ | _ <;> rcases x with i | i <;>
        obtain ⟨h0, h⟩ := Sigma.ext_iff.1 h
      · exact i.2 ⟨k, eq_of_heq h⟩
      · exact Bool.false_ne_true h0
      · exact Bool.false_ne_true h0.symm
      · exact i.2 ⟨k, eq_of_heq h⟩
    have h2 (x y : {i // i ∉ range f.slot₁} ⊕ {i // i ∉ range f.slot₂})
        (h : sideMap f (.inr (f.endEquiv x)) = sideMap f (.inr (f.endEquiv y))) : x = y := by
      rw [sideMap_endEquiv, sideMap_endEquiv] at h
      rcases x with i | i <;> rcases y with j | j <;>
        obtain ⟨h0, h⟩ := Sigma.ext_iff.1 h
      · exact congrArg Sum.inl (Subtype.ext (eq_of_heq h))
      · exact absurd h0 Bool.false_ne_true
      · exact absurd h0.symm Bool.false_ne_true
      · exact congrArg Sum.inr (Subtype.ext (eq_of_heq h))
    rintro (⟨k, c⟩ | j) (⟨l, c'⟩ | j') h
    · rcases c with _ | _ <;> rcases c' with _ | _ <;> obtain ⟨h0, h⟩ := Sigma.ext_iff.1 h
      · rw [f.slot₁.injective (eq_of_heq h)]
      · exact absurd h0 Bool.false_ne_true
      · exact absurd h0.symm Bool.false_ne_true
      · rw [f.slot₂.injective (eq_of_heq h)]
    · obtain ⟨x, rfl⟩ := f.endEquiv.surjective j'
      exact absurd h (h1 k c x)
    · obtain ⟨x, rfl⟩ := f.endEquiv.surjective j
      exact absurd h.symm (h1 l c' x)
    · obtain ⟨x, rfl⟩ := f.endEquiv.surjective j
      obtain ⟨y, rfl⟩ := f.endEquiv.surjective j'
      rw [h2 x y h]
  · rintro ⟨_ | _, i⟩
    · by_cases hi : i ∈ range f.slot₁
      · obtain ⟨k, rfl⟩ := hi
        exact ⟨.inl (k, false), rfl⟩
      · exact ⟨.inr (f.endEquiv (.inl ⟨i, hi⟩)), sideMap_endEquiv f _⟩
    · by_cases hi : i ∈ range f.slot₂
      · obtain ⟨k, rfl⟩ := hi
        exact ⟨.inl (k, true), rfl⟩
      · exact ⟨.inr (f.endEquiv (.inr ⟨i, hi⟩)), sideMap_endEquiv f _⟩

/-- The map of the two factors to the manifold. -/
def inclMap : (Σ b, (factor E₁ E₂ b).carrier) → M.carrier
  | ⟨false, z⟩ => f.incl₁ z
  | ⟨true, z⟩ => f.incl₂ z

/-- Two points of the factors coincide in the manifold exactly when they correspond to each other on
a glued end. -/
theorem inclMap_eq_iff (x y : Σ b, (factor E₁ E₂ b).carrier) :
    inclMap f x = inclMap f y ↔ x = y ∨ ∃ s q t, s(x, y) =
      s((⟨false, E₁.torusEnd (f.slot₁ s) (q, t)⟩ : Σ b, (factor E₁ E₂ b).carrier),
        ⟨true, E₂.torusEnd (f.slot₂ s) (f.seamMap s q, -t)⟩) := by
  have key (x : E₁.carrier) (y : E₂.carrier) (h : f.incl₁ x = f.incl₂ y) :
      ∃ s q t, x = E₁.torusEnd (f.slot₁ s) (q, t) ∧
        y = E₂.torusEnd (f.slot₂ s) (f.seamMap s q, -t) := by
    have hx : f.incl₁ x ∈ range f.incl₁ ∩ range f.incl₂ := ⟨⟨x, rfl⟩, ⟨y, h.symm⟩⟩
    rw [f.range_inter] at hx
    obtain ⟨s, _, ⟨⟨q, t⟩, rfl⟩, hs⟩ := mem_iUnion.1 hx
    refine ⟨s, q, t, (f.isOpenEmbedding_incl₁.injective hs).symm, ?_⟩
    exact f.isOpenEmbedding_incl₂.injective (h.symm.trans (hs.symm.trans (f.incl_seam s q t)))
  constructor
  · obtain ⟨_ | _, x⟩ := x <;> obtain ⟨_ | _, y⟩ := y <;> intro h
    · exact Or.inl (congrArg (Sigma.mk false) (f.isOpenEmbedding_incl₁.injective h))
    · obtain ⟨s, q, t, rfl, rfl⟩ := key x y h
      exact Or.inr ⟨s, q, t, rfl⟩
    · obtain ⟨s, q, t, rfl, rfl⟩ := key y x h.symm
      exact Or.inr ⟨s, q, t, Sym2.eq_swap⟩
    · exact Or.inl (congrArg (Sigma.mk true) (f.isOpenEmbedding_incl₂.injective h))
  · rintro (rfl | ⟨s, q, t, h⟩)
    · rfl
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact f.incl_seam s q t
      · exact (f.incl_seam s q t).symm

/-- The splitting of a gluing. -/
def toSplitting : TorusSplitting (TorusEnds.equiv M).2 (Fin f.numSeams)
    fun b => (TorusEnds.equiv (factor E₁ E₂ b)).2 where
  side := Equiv.ofBijective (sideMap f) (sideMap_bijective f)
  gluing := f.seamMap
  incl := inclMap f
  isLocalDiffeomorph_incl
    | false => f.isLocalDiffeomorph_incl₁
    | true => f.isLocalDiffeomorph_incl₂
  preserves_incl
    | false => f.preserves_incl₁
    | true => f.preserves_incl₂
  surjective_incl x := by
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := (f.range_union ▸ mem_univ x : x ∈ range f.incl₁ ∪ range f.incl₂)
    · exact ⟨⟨false, z⟩, rfl⟩
    · exact ⟨⟨true, z⟩, rfl⟩
  incl_end j p := by
    obtain ⟨i | i, rfl⟩ := f.endEquiv.surjective j
    · refine Eq.trans ?_ (f.incl₁_torusEnd i p)
      exact congrArg (fun e => inclMap f (unionEnd (fun b =>
        (TorusEnds.equiv (factor E₁ E₂ b)).2) e p)) (sideMap_endEquiv f (.inl i))
    · refine Eq.trans ?_ (f.incl₂_torusEnd i p)
      exact congrArg (fun e => inclMap f (unionEnd (fun b =>
        (TorusEnds.equiv (factor E₁ E₂ b)).2) e p)) (sideMap_endEquiv f (.inr i))
  incl_eq_incl_iff := inclMap_eq_iff f

end Gluing

/-! ### From splittings to gluings -/

section Splitting

/-- An element of a disjoint union, put into a given summand. -/
theorem eq_mk_transport {β : Type*} {F : β → Type*} (x : Σ b, F b) {c : β} (h : x.1 = c) :
    x = ⟨c, h ▸ x.2⟩ := by
  subst h
  rfl

variable {n : ℕ} (T : TorusSplitting (TorusEnds.equiv M).2 (Fin n)
    fun b => (TorusEnds.equiv (factor E₁ E₂ b)).2)
  (hT : ∀ k c, (T.side (.inl (k, c))).1 = c)

/-- The end of a factor at a torus. -/
def slot (c : Bool) (k : Fin n) : Fin (factor E₁ E₂ c).numEnds :=
  hT k c ▸ (T.side (.inl (k, c))).2

theorem side_inl (k : Fin n) (c : Bool) : T.side (.inl (k, c)) = ⟨c, slot T hT c k⟩ :=
  eq_mk_transport _ (hT k c)

theorem slot_injective (c : Bool) : Injective (slot T hT c) := fun k l h => by
  have h' : T.side (.inl (k, c)) = T.side (.inl (l, c)) := by
    rw [side_inl T hT, side_inl T hT, h]
  exact congrArg Prod.fst (Sum.inl_injective (T.side.injective h'))

include hT in
/-- Every piece is embedded. -/
theorem incl_injective (b : Bool) : Injective fun z => T.incl ⟨b, z⟩ := fun z w h => by
  obtain h | ⟨s, q, t, h⟩ := (T.incl_eq_incl_iff _ _).1 h
  · exact eq_of_heq (Sigma.ext_iff.1 h).2
  · have h1 : b = (T.side (.inl (s, false))).1 ∧ b = (T.side (.inl (s, true))).1 := by
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨congrArg Sigma.fst h1, congrArg Sigma.fst h2⟩
      · exact ⟨congrArg Sigma.fst h2, congrArg Sigma.fst h1⟩
    rw [hT, hT] at h1
    exact absurd (h1.1.symm.trans h1.2) Bool.false_ne_true

/-- The ends of the manifold are the remaining ends of the factors. -/
theorem exists_endEquiv :
    ∃ e : {i // i ∉ range (slot T hT false)} ⊕ {i // i ∉ range (slot T hT true)} ≃ Fin M.numEnds,
      ∀ x, T.side (.inr (e x)) = x.elim (fun i => ⟨false, i.1⟩) fun i => ⟨true, i.1⟩ := by
  let g : {i // i ∉ range (slot T hT false)} ⊕ {i // i ∉ range (slot T hT true)} →
      Σ b, Fin (factor E₁ E₂ b).numEnds :=
    fun x => x.elim (fun i => ⟨false, i.1⟩) fun i => ⟨true, i.1⟩
  have hg : Injective g := by
    rintro (i | i) (j | j) h <;> obtain ⟨h0, h⟩ := Sigma.ext_iff.1 h
    · exact congrArg Sum.inl (Subtype.ext (eq_of_heq h))
    · exact absurd h0 Bool.false_ne_true
    · exact absurd h0.symm Bool.false_ne_true
    · exact congrArg Sum.inr (Subtype.ext (eq_of_heq h))
  have hs : Injective fun j => T.side (.inr j) := T.side.injective.comp Sum.inr_injective
  have hr : range g = range fun j => T.side (.inr j) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨⟨k, c⟩ | j, h⟩ := T.side.surjective (g x)
      · rw [side_inl T hT] at h
        rcases x with i | i <;> obtain ⟨rfl, h⟩ := Sigma.ext_iff.1 h
        · exact absurd ⟨k, eq_of_heq h⟩ i.2
        · exact absurd ⟨k, eq_of_heq h⟩ i.2
      · exact ⟨j, h⟩
    · rintro ⟨j, rfl⟩
      have h (k c) : T.side (.inr j) ≠ ⟨c, slot T hT c k⟩ := fun h =>
        Sum.inr_ne_inl (T.side.injective (h.trans (side_inl T hT k c).symm))
      dsimp only
      generalize T.side (.inr j) = y at h ⊢
      rcases y with ⟨_ | _, i⟩
      · exact ⟨.inl ⟨i, fun ⟨k, hk⟩ => h k false (hk ▸ rfl)⟩, rfl⟩
      · exact ⟨.inr ⟨i, fun ⟨k, hk⟩ => h k true (hk ▸ rfl)⟩, rfl⟩
  exact ⟨(Equiv.ofInjective g hg).trans ((Equiv.setCongr hr).trans (Equiv.ofInjective _ hs).symm),
    fun x => Equiv.apply_ofInjective_symm hs _⟩

/-- The gluing of a splitting whose tori lie between the two pieces. -/
def ofSplitting : TorusGluing E₁ E₂ M where
  incl₁ := ⟨fun z => T.incl ⟨false, z⟩, (T.isLocalDiffeomorph_incl false).contMDiff.continuous⟩
  incl₂ := ⟨fun z => T.incl ⟨true, z⟩, (T.isLocalDiffeomorph_incl true).contMDiff.continuous⟩
  isOpenEmbedding_incl₁ :=
    (T.isLocalDiffeomorph_incl false).isLocalHomeomorph.isOpenEmbedding_of_injective
      (incl_injective T hT false)
  isOpenEmbedding_incl₂ :=
    (T.isLocalDiffeomorph_incl true).isLocalHomeomorph.isOpenEmbedding_of_injective
      (incl_injective T hT true)
  isLocalDiffeomorph_incl₁ := T.isLocalDiffeomorph_incl false
  isLocalDiffeomorph_incl₂ := T.isLocalDiffeomorph_incl true
  preserves_incl₁ := T.preserves_incl false
  preserves_incl₂ := T.preserves_incl true
  numSeams := n
  slot₁ := ⟨slot T hT false, slot_injective T hT false⟩
  slot₂ := ⟨slot T hT true, slot_injective T hT true⟩
  seamMap := T.gluing
  incl_seam k q t := by
    refine (T.incl_eq_incl_iff _ _).2 (Or.inr ⟨k, q, t, ?_⟩)
    rw [side_inl T hT, side_inl T hT]
    rfl
  range_union := eq_univ_of_forall fun x => by
    obtain ⟨⟨_ | _, z⟩, rfl⟩ := T.surjective_incl x
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr ⟨z, rfl⟩
  range_inter := by
    ext x
    constructor
    · rintro ⟨⟨z, rfl⟩, ⟨w, h⟩⟩
      obtain h | ⟨s, q, t, h⟩ := (T.incl_eq_incl_iff _ _).1 h.symm
      · exact absurd (congrArg Sigma.fst h) Bool.false_ne_true
      · rw [side_inl T hT, side_inl T hT] at h
        rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
        · exact mem_iUnion.2 ⟨s, z, ⟨(q, t), (eq_of_heq (Sigma.ext_iff.1 h).2).symm⟩, rfl⟩
        · exact absurd (congrArg Sigma.fst h) Bool.false_ne_true
    · intro hx
      obtain ⟨s, _, ⟨⟨q, t⟩, rfl⟩, rfl⟩ := mem_iUnion.1 hx
      refine ⟨⟨_, rfl⟩, ⟨E₂.torusEnd (slot T hT true s) (T.gluing s q, -t), ?_⟩⟩
      refine (T.incl_eq_incl_iff _ _).2 (Or.inr ⟨s, q, t, ?_⟩)
      rw [side_inl T hT, side_inl T hT]
      exact Sym2.eq_swap
  endEquiv := (exists_endEquiv T hT).choose
  incl₁_torusEnd i p := Eq.trans (congrArg (fun e => T.incl (unionEnd _ e p))
    ((exists_endEquiv T hT).choose_spec (.inl i)).symm) (T.incl_end _ p)
  incl₂_torusEnd i p := Eq.trans (congrArg (fun e => T.incl (unionEnd _ e p))
    ((exists_endEquiv T hT).choose_spec (.inr i)).symm) (T.incl_end _ p)

end Splitting

/-! ### The equivalence -/

/-- A gluing is determined by its maps and the numbering of its ends. -/
theorem eq_of_endEquiv_eq (f : TorusGluing E₁ E₂ M)
    (e : {i // i ∉ range f.slot₁} ⊕ {i // i ∉ range f.slot₂} ≃ Fin M.numEnds) (he : f.endEquiv = e)
    (h₁ : ∀ i p, f.incl₁ (E₁.torusEnd i.1 p) = M.torusEnd (e (Sum.inl i)) p)
    (h₂ : ∀ i p, f.incl₂ (E₂.torusEnd i.1 p) = M.torusEnd (e (Sum.inr i)) p) :
    { f with
      endEquiv := e
      incl₁_torusEnd := h₁
      incl₂_torusEnd := h₂ } = f := by
  subst he
  rfl

/-- A splitting is determined by its maps and the numbering of its ends. -/
theorem splitting_ext {n : ℕ} {T T' : TorusSplitting (TorusEnds.equiv M).2 (Fin n)
    fun b => (TorusEnds.equiv (factor E₁ E₂ b)).2} (h₁ : T.side = T'.side)
    (h₂ : T.gluing = T'.gluing) (h₃ : T.incl = T'.incl) : T = T' := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := T
  obtain ⟨_, _, _, _, _, _, _, _⟩ := T'
  obtain rfl := h₁
  obtain rfl := h₂
  obtain rfl := h₃
  rfl

variable (E₁ E₂ M) in
/-- **Gluings along tori** are the official splittings into two pieces whose tori, numbered, have
their first sides on the first piece and their second sides on the second piece. -/
def equiv : TorusGluing E₁ E₂ M ≃ Σ n : ℕ,
    {T : TorusSplitting (TorusEnds.equiv M).2 (Fin n)
      fun b => (TorusEnds.equiv (factor E₁ E₂ b)).2 // ∀ k c, (T.side (.inl (k, c))).1 = c} where
  toFun f := ⟨f.numSeams, toSplitting f, fun k c => by cases c <;> rfl⟩
  invFun T := ofSplitting T.2.1 T.2.2
  left_inv f := by
    refine eq_of_endEquiv_eq f _ (Equiv.ext fun x => ?_) _ _
    refine Sum.inr_injective ((sideMap_bijective f).1 ((sideMap_endEquiv f x).trans ?_))
    exact ((exists_endEquiv (toSplitting f) _).choose_spec x).symm
  right_inv T := by
    obtain ⟨n, T, hT⟩ := T
    refine congrArg (Sigma.mk n) (Subtype.ext (splitting_ext (Equiv.ext ?_) rfl (funext ?_)))
    · rintro (⟨k, _ | _⟩ | j)
      · exact (side_inl T hT k false).symm
      · exact (side_inl T hT k true).symm
      · obtain ⟨x, rfl⟩ := (ofSplitting T hT).endEquiv.surjective j
        exact (sideMap_endEquiv (ofSplitting T hT) x).trans
          ((exists_endEquiv T hT).choose_spec x).symm
    · rintro ⟨_ | _, z⟩ <;> rfl

end Published3.Links.TorusGluings
