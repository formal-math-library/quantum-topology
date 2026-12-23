import Canon.Models.CoherentNerve.Face

universe u

namespace Canon.Models.CoherentNerve

open CategoryTheory SimplicialCategory SSet MonoidalCategory

variable {J : Type u} [LinearOrder J]

/-- The chains of paths from `a` to `c` whose smallest path (hence every path) passes through
`b`. -/
def pathsThrough (a c : SimplicialThickening J) (b : J) : (nerve (a ⟶ c)).Subcomplex where
  obj _ := {x | b ∈ (x.obj 0).I}
  map _ x hx := (x.map (homOfLE (Fin.zero_le _))).hom.1.1 hx

/-- The part up to `b` of a chain of paths through `b`. -/
def chainBefore {a c : SimplicialThickening J} (b : SimplicialThickening J) {m : ℕ}
    (z : ComposableArrows (a ⟶ c) m) (hz : b.as ∈ (z.obj 0).I) :
    ComposableArrows (a ⟶ b) m where
  obj k :=
    { I := (z.obj k).I ∩ Set.Iic b.as
      left := ⟨(z.obj k).left, (z.obj 0).left_le _ hz⟩
      right := ⟨(z.map (homOfLE (Fin.zero_le k))).hom.1.1 hz, le_rfl⟩
      left_le := fun _ ht => (z.obj k).left_le _ ht.1
      le_right := fun _ ht => ht.2 }
  map φ := InducedCategory.homMk (homOfLE (Set.inter_subset_inter_left _ (z.map φ).hom.1.1))
  map_id _ := pathHom_ext _ _
  map_comp _ _ := pathHom_ext _ _

/-- The part from `b` on of a chain of paths through `b`. -/
def chainAfter {a c : SimplicialThickening J} (b : SimplicialThickening J) {m : ℕ}
    (z : ComposableArrows (a ⟶ c) m) (hz : b.as ∈ (z.obj 0).I) :
    ComposableArrows (b ⟶ c) m where
  obj k :=
    { I := (z.obj k).I ∩ Set.Ici b.as
      left := ⟨(z.map (homOfLE (Fin.zero_le k))).hom.1.1 hz, le_rfl⟩
      right := ⟨(z.obj k).right, (z.obj 0).le_right _ hz⟩
      left_le := fun _ ht => ht.2
      le_right := fun _ ht => (z.obj k).le_right _ ht.1 }
  map φ := InducedCategory.homMk (homOfLE (Set.inter_subset_inter_left _ (z.map φ).hom.1.1))
  map_id _ := pathHom_ext _ _
  map_comp _ _ := pathHom_ext _ _

/-- Composition `Map(a, b) ⊗ Map(b, c) ⟶ Map(a, c)` in Mathlib's simplicial thickening is onto
the chains of paths through `b` (Lurie, HTT, proof of 1.1.5.10). -/
theorem range_eComp (a b c : SimplicialThickening J) :
    Subcomplex.range (eComp SSet a b c) = pathsThrough a c b.as := by
  ext d x
  constructor
  · rintro ⟨y, rfl⟩
    exact Or.inl (y.1.obj 0).right
  · intro hx
    refine ⟨(chainBefore b x hx, chainAfter b x hx), ?_⟩
    refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext ?_)
      (fun _ _ _ => pathHom_ext _ _)
    ext t
    change t ∈ ((x.obj k).I ∩ Set.Iic b.as) ∪ ((x.obj k).I ∩ Set.Ici b.as) ↔ t ∈ (x.obj k).I
    constructor
    · rintro (ht | ht)
      exacts [ht.1, ht.1]
    · intro ht
      rcases le_total t b.as with h | h
      exacts [Or.inl ⟨ht, h⟩, Or.inr ⟨ht, h⟩]

/-- A path from `a` to `b` is the part up to `b` of its composite with a path from `b`. -/
lemma path_I_eq_inter_Iic {a b c : SimplicialThickening J} (p : a ⟶ b) (q : b ⟶ c) :
    p.I = (p.I ∪ q.I) ∩ Set.Iic b.as := by
  ext t
  constructor
  · intro ht
    exact ⟨Or.inl ht, p.le_right _ ht⟩
  · rintro ⟨ht | ht, htb⟩
    · exact ht
    · rw [le_antisymm htb (q.left_le _ ht)]
      exact p.right

/-- A path from `b` to `c` is the part from `b` on of its composite with a path to `b`. -/
lemma path_I_eq_inter_Ici {a b c : SimplicialThickening J} (p : a ⟶ b) (q : b ⟶ c) :
    q.I = (p.I ∪ q.I) ∩ Set.Ici b.as := by
  ext t
  constructor
  · intro ht
    exact ⟨Or.inr ht, q.left_le _ ht⟩
  · rintro ⟨ht | ht, htb⟩
    · rw [le_antisymm (p.le_right _ ht) htb]
      exact q.left
    · exact ht

/-- Composition `Map(a, b) ⊗ Map(b, c) ⟶ Map(a, c)` in Mathlib's simplicial thickening is a
monomorphism, so it identifies `Map(a, b) ⊗ Map(b, c)` with the chains through `b`. -/
theorem mono_eComp (a b c : SimplicialThickening J) : Mono (eComp SSet a b c) := by
  have : ∀ d, Mono ((eComp SSet a b c).app d) := fun d => by
    rw [mono_iff_injective]
    intro x y h
    have hI : ∀ k, (x.1.obj k).I ∪ (x.2.obj k).I = (y.1.obj k).I ∪ (y.2.obj k).I :=
      fun k => congrArg (fun z : ComposableArrows (a ⟶ c) _ => (z.obj k).I) h
    refine Prod.ext ?_ ?_
    · refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext ?_)
        (fun _ _ _ => pathHom_ext _ _)
      rw [path_I_eq_inter_Iic (x.1.obj k) (x.2.obj k),
        path_I_eq_inter_Iic (y.1.obj k) (y.2.obj k), hI k]
    · refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext ?_)
        (fun _ _ _ => pathHom_ext _ _)
      rw [path_I_eq_inter_Ici (x.1.obj k) (x.2.obj k),
        path_I_eq_inter_Ici (y.1.obj k) (y.2.obj k), hI k]
  exact NatTrans.mono_of_mono_app _

end Canon.Models.CoherentNerve
