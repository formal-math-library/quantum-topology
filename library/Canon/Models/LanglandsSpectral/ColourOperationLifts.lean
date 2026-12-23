import Canon.LanglandsStatement.HeckeActionOperad.AlgebraPart

/-!
# Parts of a kept operation without a lift

An operation of Hecke actions with a colour as output gives one of the factorisation operad, but
not every part of the latter comes from a part of the former: a part may merge two labels of a
colour that acts with two different labels of the module.  So a point of the spaces of
representations is not determined by its restriction to the parts that come from Hecke actions.

## Main results

* `LanglandsSpectral.ColourLifts.not_exists_lift_mergedPart`
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

namespace LanglandsSpectral.ColourLifts

/-- The colour of the first position has `m + 1` labels, that of the second has one. -/
def pair (m : ℕ) : FactorisationOperad.{w} where
  index := FinPtd.of 2
  colour := (![.whole m true, .whole 0 true] : Fin 2 → FactorisationColour.{w})

/-- One Hecke colour with one label. -/
def single : FactorisationOperad.{w} where
  index := FinPtd.of 1
  colour _ := .whole 0 true

/-- The first position is forgotten and the second kept. -/
def second (m : ℕ) : pair.{w} m ⟶ single.{w} where
  index := (![none, some 0] : Fin 2 → Option (Fin 1))
  label _ _ _ _ := ⟨0, Nat.succ_pos _⟩
  reflects a _ _ i i' _ := by
    revert i i'
    fin_cases a <;> exact fun _ _ => trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j := ⟨(1 : Fin 2), by
    refine ⟨congrArg some (Subsingleton.elim (α := Fin 1) _ b), ⟨0, Nat.succ_pos _⟩, rfl, ?_⟩
    exact Subsingleton.elim (α := Fin 1) _ j⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
  before_trans _ _ _ _ _ h := h.elim
  before_total b j a a' := by
    have key : ∀ (a : Fin 2) (b : Fin 1),
        (![none, some 0] : Fin 2 → Option (Fin 1)) a = some b → a = 1 := by decide
    rintro ⟨-, h, -⟩ ⟨-, h', -⟩ hne
    exact absurd ((key a b h).trans (key a' b h').symm) hne

/-- The two labels of the first colour merged into one. -/
def merge : pair.{w} 1 ⟶ pair.{w} 0 where
  index := (fun a => some a : Fin 2 → Option (Fin 2))
  label _ _ _ _ := ⟨0, Nat.succ_pos _⟩
  reflects a _ _ i i' _ := by
    revert i i'
    fin_cases a <;> exact fun _ _ => trivial
  isHecke_eq_false a b h hk := by
    revert hk
    fin_cases b <;> exact fun hk => nomatch hk
  exists_eq_label b _ j := ⟨b, by
    refine ⟨rfl, ⟨0, Nat.succ_pos _⟩, ?_, ?_⟩
    · fin_cases b <;> rfl
    · revert j
      fin_cases b <;> exact fun j => Subsingleton.elim (α := Fin 1) _ j⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
  before_trans _ _ _ _ _ h := h.elim
  before_total b j a a' := by
    rintro ⟨-, h, -⟩ ⟨-, h', -⟩ hne
    exact absurd ((Option.some_injective _ h).trans (Option.some_injective _ h').symm) hne

/-- A Hecke colour with two labels and one with one label, and the module without labels. -/
def source : HeckeActionOperad.{w} where
  points := pair 1
  scalars := MarkedFin.of 0
  size := 0

/-- One colour and the module with two labels. -/
def target : HeckeActionOperad.{w} where
  points := single
  scalars := MarkedFin.of 0
  size := 2

/-- The first colour acts by its two labels and the second is kept. -/
def acting : source.{w} ⟶ target.{w} where
  points := second 1
  scalars := fun a => Fin.elim0 a
  act a := Fin.cases (motive := fun a : Fin 2 => Option (((pair.{w} 1).colour a).Label → Fin 2))
    (some fun i => i) (fun _ => none) a
  index_of_act a h := by
    revert h
    fin_cases a
    · exact fun _ => rfl
    · exact fun h => nomatch h
  cluster_of_act a h := by
    revert h
    fin_cases a
    · exact fun _ _ _ => trivial
    · exact fun h => nomatch h
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' h h' hne := by
    have key : ∀ a : Fin 2, (Fin.cases (motive := fun a : Fin 2 =>
        Option (((pair.{w} 1).colour a).Label → Fin 2)) (some fun i => i) (fun _ => none) a).isSome →
        a = 0 := fun a => Fin.cases (fun _ => rfl) (fun _ h => nomatch h) a
    exact absurd ((key a h.1).trans (key a' h'.1).symm) hne

/-- The operation with the second colour as output. -/
def operation : ColourOperation.{w} := ⟨source, target, acting, (0 : Fin 1)⟩

/-- The part of its value at the factorisation operad with the labels merged. -/
def merged : Operation FactorisationOperad.toFinPtd.{w} :=
  ⟨pair 0, single, second 0, (0 : Fin 1)⟩

/-- The map to that part. -/
noncomputable def mergedPart :
    (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{w}).obj operation ⟶ merged.{w} where
  pre := merge
  post := 𝟙 _
  fac := by
    refine (congrArg (merge ≫ ·) (Category.comp_id _)).trans ?_
    refine FactorisationOperad.Hom.ext_of (funext fun a => ?_)
      (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun b j a a' => ⟨?_, fun h => h.elim⟩
    · fin_cases a <;> rfl
    · rintro ⟨-, -, ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩⟩ <;> exact h
  map_root := rfl

/-- **The part has no lift**: it is the value of no map out of the operation. -/
theorem not_exists_lift_mergedPart :
    ¬ ∃ (κ : ColourOperation.{w}) (g : operation ⟶ κ)
      (h : (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{w}).obj κ = merged),
      (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{w}).map g ≫ eqToHom h =
        mergedPart := by
  rintro ⟨⟨⟨P, s₁, n⟩, ⟨Q, s₂, m⟩, o, r⟩, g, h, hg⟩
  obtain ⟨hP, hQ, ho, hr⟩ := InfinityCat.Operation.mk.inj h
  change P = pair 0 at hP
  change Q = single at hQ
  subst hP hQ
  have key : ∀ {x y : Operation FactorisationOperad.toFinPtd.{w}} (q : x ⟶ y) {z} (e : y = z),
      HEq (q ≫ eqToHom e).pre q.pre := by
    intro x y q z e
    subst e
    simp
  have hpre : g.pre.points = merge := eq_of_heq ((key _ h).symm.trans
    (heq_of_eq (congrArg Operation.Hom.pre hg)))
  have hb : g.pre.points.index (0 : Fin 2) = some (0 : Fin 2) :=
    congrArg (fun q => q.index (0 : Fin 2)) hpre
  have hact : HeckeActionOperad.compAct g.pre (o ≫ g.post) (0 : Fin 2) =
      some fun i => i :=
    congrArg (fun q => q.act (0 : Fin 2)) g.fac
  rw [HeckeActionOperad.compAct_of_index _ _ hb] at hact
  obtain ⟨l, -, hl⟩ := Option.map_eq_some_iff.1 hact
  have h₀ := congrFun hl (0 : Fin 2)
  have h₁ := congrFun hl (1 : Fin 2)
  have e : g.pre.points.label (0 : Fin 2) (0 : Fin 2) hb (0 : Fin 2) =
      g.pre.points.label (0 : Fin 2) (0 : Fin 2) hb (1 : Fin 2) :=
    Subsingleton.elim (α := Fin 1) _ _
  rw [e, h₁] at h₀
  exact absurd h₀ (show (1 : Fin 2) ≠ 0 by decide)

end LanglandsSpectral.ColourLifts
